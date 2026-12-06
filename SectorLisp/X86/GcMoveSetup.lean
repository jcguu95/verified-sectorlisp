import SectorLisp.X86.RepMove

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Exact fixed-image continuation at the GC return address. Partition bytes
are executed as their real ADD DL,DL and CMP AL,0 instructions. -/
def gcMovePrep1 (st : State) := execute (.mov (.reg .di) (.reg .dx)) 2 st
def gcMovePrep2 (st : State) := execute (.aluByte .add .dl (.reg .dl)) 2 (gcMovePrep1 st)
def gcMovePrep3 (st : State) := execute (.alu .sub (.reg .cx) (.reg .si)) 2 (gcMovePrep2 st)
def gcMovePrep4 (st : State) := execute (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 0))) 2 (gcMovePrep3 st)

macro "gc_move_prep_simp" : tactic => `(tactic| simp [gcMovePrep1, gcMovePrep2,
  gcMovePrep3, gcMovePrep4, execute, readByteOperand, byteAluData,
  writeByteReg, byteRegWord, byteRegHigh, setReg, setIp,
  readOperand, writeOperand, aluResult, setFlags])

theorem gc_move_prep_memory (st : State) : (gcMovePrep4 st).memory = st.memory := rfl

theorem gc_move_prep_segments (st : State) : (gcMovePrep4 st).segments = st.segments := rfl

/-- SI/SP/AX and all other unaffected registers survive both byte instructions.
Only DI, DX and CX change during this fixed four-instruction prefix. -/
theorem gc_move_prep_reg_frame (st : State) (r : Reg)
    (di : r ≠ .di) (dx : r ≠ .dx) (cx : r ≠ .cx) :
    (gcMovePrep4 st).regs r = st.regs r := by
  cases r <;> gc_move_prep_simp <;> simp_all

theorem gc_move_prep_di_cx (st : State) :
    (gcMovePrep4 st).regs .di = st.regs .dx ∧
    (gcMovePrep4 st).regs .cx = st.regs .cx - st.regs .si := by
  constructor <;> gc_move_prep_simp

theorem gc_move_prep_direction (st : State) :
    (gcMovePrep4 st).flags.direction = st.flags.direction := by
  simp [gcMovePrep4, gcMovePrep3, gcMovePrep2, gcMovePrep1,
    execute, byteAluData, byteAluFlags, aluFlags, setFlags,
    writeByteReg, writeOperand, readOperand, setReg, setIp]

/-- Byte stores are absent from this phase, so executable-prefix preservation
follows from actual unchanged memory/CS. All four fetched windows are fixed. -/
theorem gc_move_prep_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 455) :
    Steps 4 st (gcMovePrep4 st) ∧ RuntimeCodeLoaded (gcMovePrep4 st) ∧ (gcMovePrep4 st).ip = 463 := by
  have ip1 : (gcMovePrep1 st).ip = 457 := by
    change st.ip + 2 = 457
    rw [entry]
    rfl
  have ip2 : (gcMovePrep2 st).ip = 459 := by
    change (byteAluData (setIp (gcMovePrep1 st) ((gcMovePrep1 st).ip + 2)) .add .dl
      (readByteOperand (gcMovePrep1 st) (.reg .dl))).ip = 459
    rw [byteAlu_ip]
    change (gcMovePrep1 st).ip + 2 = 459
    rw [ip1]
    rfl
  have ip3 : (gcMovePrep3 st).ip = 461 := by
    change (gcMovePrep2 st).ip + 2 = 461
    rw [ip2]
    rfl
  have ip4 : (gcMovePrep4 st).ip = 463 := by
    change (byteAluData (setIp (gcMovePrep3 st) ((gcMovePrep3 st).ip + 2)) .cmp .al
      (BitVec.ofNat 8 0)).ip = 463
    rw [byteAlu_ip]
    change (gcMovePrep3 st).ip + 2 = 463
    rw [ip3]
    rfl
  have code1 : RuntimeCodeLoaded (gcMovePrep1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcMovePrep2 st) := loaded
  have code3 : RuntimeCodeLoaded (gcMovePrep3 st) := loaded
  have code4 : RuntimeCodeLoaded (gcMovePrep4 st) := loaded
  exact ⟨.succ (step_runtime_loaded loaded 455 entry (by decide) (by decide))
    (.succ (step_runtime_loaded code1 457 ip1 (by decide) (by decide))
      (.succ (step_runtime_loaded code2 459 ip2 (by decide) (by decide))
        (.succ (step_runtime_loaded code3 461 ip3 (by decide) (by decide)) (.zero _)))), code4, ip4⟩

/-- The SUB count comes from the actual frontier and saved scratch base,
rather than an assumed REP byte count. No 16-bit subtraction wrap occurs. -/
theorem gc_move_prep_count {st : State} {h : Heap} {mark base count : Nat}
    (heap : StagedHeap st h mark base (base + count))
    (si : st.regs .si = encodeCell base) :
    (gcMovePrep4 st).regs .cx = BitVec.ofNat 16 (4 * count) := by
  rw [(gc_move_prep_di_cx st).2, heap.frontier, si]
  apply BitVec.eq_of_toNat_eq
  have baseBound : base < 8192 := by have := heap.capacity; omega
  rw [BitVec.toNat_sub, encodeCell_toNat heap.capacity, encodeCell_toNat baseBound]
  simp only [BitVec.toNat_ofNat]
  have capacity := heap.capacity
  omega


/-- Complete fixed-image tail from the recursive GC return address 455 through
count preparation, forward REP, frontier update, saved-environment POP and RET.
The heap, register and return conclusions come from actual instruction actions. -/
theorem gc_move_tail_refines {st : State} {h : Heap} {mark base count : Nat}
    (heap : StagedHeap st h mark base (base + count)) (closed : OldClosed h mark)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 455)
    (cs : st.segments .cs = 0x7c0) (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (forward : st.flags.direction = false)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark)
    (stack : (st.regs .sp).toNat + 3 < 32768) :
    Steps 8 st (gcMove4 (gcMovePrep4 st)) ∧
    MachineHeap (gcMove4 (gcMovePrep4 st)) (C.compactHeap h mark base count) (mark + count) ∧
    (gcMove4 (gcMovePrep4 st)).ip = loadWord st .ss (st.regs .sp + 2) ∧
    (gcMove4 (gcMovePrep4 st)).regs .dx = loadWord st .ss (st.regs .sp) ∧
    (gcMove4 (gcMovePrep4 st)).regs .sp = st.regs .sp + 4 ∧
    (gcMove4 (gcMovePrep4 st)).regs .ax = st.regs .ax := by
  let prep := gcMovePrep4 st
  have stageMemory : prep.memory = st.memory := gc_move_prep_memory st
  have stageSegments : prep.segments = st.segments := gc_move_prep_segments st
  have prepCs : prep.segments .cs = 0x7c0 := by rw [stageSegments]; exact cs
  have prepDs : prep.segments .ds = 0x7c0 := by rw [stageSegments]; exact heap.ds
  have prepEs : prep.segments .es = 0x7c0 := by rw [stageSegments]; exact es
  have prepSs : prep.segments .ss = 0x7c0 := by rw [stageSegments]; exact ss
  have prepForward : prep.flags.direction = false := (gc_move_prep_direction st).trans forward
  have prepSi : prep.regs .si = encodeCell base := by
    rw [gc_move_prep_reg_frame st .si (by decide) (by decide) (by decide)]
    exact si
  have prepDi : prep.regs .di = encodeCell mark := (gc_move_prep_di_cx st).1.trans dx
  have prepCx : prep.regs .cx = BitVec.ofNat 16 (4 * count) := gc_move_prep_count heap si
  have prepSp : prep.regs .sp = st.regs .sp :=
    gc_move_prep_reg_frame st .sp (by decide) (by decide) (by decide)
  have prepAx : prep.regs .ax = st.regs .ax :=
    gc_move_prep_reg_frame st .ax (by decide) (by decide) (by decide)
  have capacity : base + count < 8192 := heap.capacity
  have order : mark ≤ base := heap.order
  have countNat : (prep.regs .cx).toNat = 4 * count := by
    rw [prepCx]
    simp only [BitVec.toNat_ofNat]
    omega
  have siNat : (prep.regs .si).toNat = 32768 + 4 * base := by
    rw [prepSi, encodeCell_toNat (by omega)]
  have diNat : (prep.regs .di).toNat = 32768 + 4 * mark := by
    rw [prepDi, encodeCell_toNat (by omega)]
  have heapDestination : 32768 ≤ (prep.regs .di).toNat := by rw [diNat]; omega
  have sourceBound : (prep.regs .si).toNat + (prep.regs .cx).toNat < 65536 := by
    rw [siNat, countNat]
    omega
  have destinationBound : (prep.regs .di).toNat + (prep.regs .cx).toNat < 65536 := by
    rw [diNat, countNat]
    omega
  obtain ⟨first, prepLoaded, prepEntry⟩ := gc_move_prep_runtime loaded entry
  have second := gc_move_runtime_steps prepLoaded prepEntry prepForward prepCs prepDs prepEs
    heapDestination sourceBound destinationBound
  have outHeap := gc_move_machineHeap heap closed stageMemory (congrFun stageSegments .ds)
    prepEs prepForward prepSi prepDi prepCx
  obtain ⟨returnIp, savedEnvironment, outSp, outAx⟩ :=
    gc_move_return prepForward prepDs prepEs prepSs heapDestination sourceBound destinationBound
      (by rw [prepSp]; exact stack)
  have returnWord : loadWord prep .ss (prep.regs .sp + 2) = loadWord st .ss (st.regs .sp + 2) := by
    unfold loadWord
    rw [stageMemory, stageSegments, prepSp]
  have envWord : loadWord prep .ss (prep.regs .sp) = loadWord st .ss (st.regs .sp) := by
    unfold loadWord
    rw [stageMemory, stageSegments, prepSp]
  exact ⟨steps_trans first second, outHeap, returnIp.trans returnWord,
    savedEnvironment.trans envWord, by rw [outSp, prepSp], outAx.trans prepAx⟩

/-- The real move tail returns the exact logical Lisp pointer in the compacted
heap. This is the representation boundary after relocation; it preserves
pointer identity rather than identifying values only by their unfolded trees.
The recursive copier must still establish the staged heap and AX premises. -/
theorem gc_move_tail_lisp_result {st : State} {h : Heap} {mark base count : Nat} {root : Ptr}
    (heap : StagedHeap st h mark base (base + count)) (closed : OldClosed h mark)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 455)
    (cs : st.segments .cs = 0x7c0) (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (forward : st.flags.direction = false)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark)
    (stack : (st.regs .sp).toNat + 3 < 32768)
    (result : st.regs .ax = encodeGcPtr mark base root)
    (rootBound : PtrInHeap (base + count) root)
    (rootAllowed : C.Allowed mark base (base + count) root) :
    Steps 8 st (gcMove4 (gcMovePrep4 st)) ∧
    MachineHeap (gcMove4 (gcMovePrep4 st)) (C.compactHeap h mark base count) (mark + count) ∧
    (gcMove4 (gcMovePrep4 st)).regs .ax = encodePtr (mapPtr (C.renumber mark base) root) ∧
    PtrInHeap (mark + count) (mapPtr (C.renumber mark base) root) := by
  obtain ⟨trace, represented, returned, environment, outSp, outAx⟩ :=
    gc_move_tail_refines heap closed loaded entry cs es ss forward si dx stack
  refine ⟨trace, represented, outAx.trans result, ?_⟩
  simpa only [Nat.add_sub_cancel_left] using
    mapped_ptr_bound heap.order heap.lower rootBound rootAllowed

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_move_prep_memory
#print axioms SectorLisp.X86.gc_move_prep_segments
#print axioms SectorLisp.X86.gc_move_prep_reg_frame
#print axioms SectorLisp.X86.gc_move_prep_di_cx
#print axioms SectorLisp.X86.gc_move_prep_direction
#print axioms SectorLisp.X86.gc_move_prep_runtime
#print axioms SectorLisp.X86.gc_move_prep_count

#print axioms SectorLisp.X86.gc_move_tail_refines

#print axioms SectorLisp.X86.gc_move_tail_lisp_result
