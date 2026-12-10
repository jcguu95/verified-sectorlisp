import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.GcMoveBytes

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem repMovsbLoop_setIp (count : Nat) (st : State) (ip : Word) :
    repMovsbLoop count (setIp st ip) = setIp (repMovsbLoop count st) ip := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih =>
    change repMovsbLoop n (setReg (movsbData (setIp st ip)) .cx (st.regs .cx - 1)) = _
    have commute : setReg (movsbData (setIp st ip)) .cx (st.regs .cx - 1) =
        setIp (setReg (movsbData st) .cx (st.regs .cx - 1)) ip := rfl
    rw [commute, ih]
    rfl

private theorem repMovsbData_setIp (st : State) (ip : Word) :
    repMovsbData (setIp st ip) = setIp (repMovsbData st) ip :=
  repMovsbLoop_setIp _ st ip

theorem execute_repMovsb (st : State) (length : Nat) :
    execute .repMovsb length st = setIp (repMovsbData st) (st.ip + BitVec.ofNat 16 length) :=
  repMovsbData_setIp st _

/-- Exact fixed machine-byte certificates for both REP MOVSB sites. -/
theorem intern_rep_decode : decode (Binary.bytes.drop 219) = some (.repMovsb, 2) := by decide

theorem gc_rep_decode : decode (Binary.bytes.drop 463) = some (.repMovsb, 2) := by decide

theorem gc_rep_runtime_step {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 463) :
    step st = some (execute .repMovsb 2 st) := by
  exact step_runtime_loaded loaded 463 entry (by decide) (by decide)

/-- All executable and bounded stack bytes lie below the heap destination.
This proves a real per-byte frame from the actual REP stores and offset bounds. -/
theorem repMovsbData_low_byte {st : State} (forward : st.flags.direction = false)
    (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (heapDestination : 32768 ≤ (st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536)
    {p : Address} (low : p.toNat < 64512) :
    (repMovsbData st).memory p = st.memory p := by
  apply repMovsbData_frame st forward ds es sourceBound destinationBound
  intro i inside eq
  have number := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at number
  rw [physical_boot_toNat] at number
  omega

theorem gc_rep_runtime_loaded {st : State} (loaded : RuntimeCodeLoaded st)
    (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (heapDestination : 32768 ≤ (st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536) :
    RuntimeCodeLoaded (execute .repMovsb 2 st) := by
  intro i hi
  rw [execute_repMovsb]
  change ((repMovsbData st).memory (physical ((repMovsbData st).segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
  rw [repMovsbData_segments]
  have point : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat = 31744 + i := by
    rw [cs, physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [repMovsbData_low_byte forward ds es heapDestination sourceBound destinationBound (by rw [point]; omega)]
  exact loaded i hi

/-- REP does not alter either byte of a bounded caller return word. -/
theorem gc_rep_stack_word {st : State} (forward : st.flags.direction = false)
    (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (heapDestination : 32768 ≤ (st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536)
    (offset : Word) (stackBound : offset.toNat + 1 < 32768) :
    loadWord (execute .repMovsb 2 st) .ss offset = loadWord st .ss offset := by
  rw [execute_repMovsb]
  change read16 (repMovsbData st).memory (physical ((repMovsbData st).segments .ss) offset) = _
  rw [repMovsbData_segments, ss]
  unfold loadWord read16
  rw [ss]
  have low : (physical 0x7c0 offset).toNat < 64512 := by rw [physical_boot_toNat]; omega
  have lowNext : (physical 0x7c0 offset + 1).toNat < 64512 := by
    simp only [BitVec.toNat_add, show (1 : Address).toNat = 1 from by decide]
    rw [physical_boot_toNat]
    omega
  rw [repMovsbData_low_byte forward ds es heapDestination sourceBound destinationBound low,
    repMovsbData_low_byte forward ds es heapDestination sourceBound destinationBound lowNext]


/-- At the real GC move site, the byte-count word is four times the scratch
cell count. These input registers and capacity imply the complete REP bounds. -/
theorem gc_rep_registers {st : State} {mark base count : Nat}
    (forward : st.flags.direction = false) (order : mark ≤ base)
    (capacity : base + count < 8192)
    (si : st.regs .si = encodeCell base) (di : st.regs .di = encodeCell mark)
    (cx : st.regs .cx = BitVec.ofNat 16 (4 * count)) :
    (execute .repMovsb 2 st).regs .si = encodeCell (base + count) ∧
    (execute .repMovsb 2 st).regs .di = encodeCell (mark + count) ∧
    (execute .repMovsb 2 st).regs .cx = 0 := by
  have siNat : (st.regs .si).toNat = 32768 + 4 * base := by
    rw [si, encodeCell_toNat (by omega)]
  have diNat : (st.regs .di).toNat = 32768 + 4 * mark := by
    rw [di, encodeCell_toNat (by omega)]
  have cxNat : (st.regs .cx).toNat = 4 * count := by
    rw [cx]
    simp only [BitVec.toNat_ofNat]
    omega
  have sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536 := by
    rw [siNat, cxNat]
    omega
  have destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536 := by
    rw [diNat, cxNat]
    omega
  rw [execute_repMovsb]
  change (repMovsbData st).regs .si = encodeCell (base + count) ∧
    (repMovsbData st).regs .di = encodeCell (mark + count) ∧
    (repMovsbData st).regs .cx = 0
  refine ⟨?_, ?_, repMovsbData_cx_zero st forward sourceBound destinationBound⟩
  · have regs := repMovsbLoop_forward_regs (st.regs .cx).toNat st forward (Nat.le_refl _)
      sourceBound destinationBound .si
    change (repMovsbData st).regs .si = _ at regs
    rw [regs, siNat, cxNat]
    unfold encodeCell
    apply congrArg (BitVec.ofNat 16)
    omega
  · have regs := repMovsbLoop_forward_regs (st.regs .cx).toNat st forward (Nat.le_refl _)
      sourceBound destinationBound .di
    change (repMovsbData st).regs .di = _ at regs
    rw [regs, diNat, cxNat]
    unfold encodeCell
    apply congrArg (BitVec.ofNat 16)
    omega

def gcMove1 (st : State) := execute .repMovsb 2 st
def gcMove2 (st : State) := execute (.mov (.reg .cx) (.reg .di)) 2 (gcMove1 st)
def gcMove3 (st : State) := execute (.pop .dx) 1 (gcMove2 st)
def gcMove4 (st : State) := execute .ret 1 (gcMove3 st)

/-- All four actual epilogue instructions can be fetched using only the runtime
prefix. REP-derived separation preserves that prefix through its real stores. -/
theorem gc_move_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 463)
    (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (heapDestination : 32768 ≤ (st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536) :
    Steps 4 st (gcMove4 st) := by
  have code1 : RuntimeCodeLoaded (gcMove1 st) :=
    gc_rep_runtime_loaded loaded forward cs ds es heapDestination sourceBound destinationBound
  have code2 : RuntimeCodeLoaded (gcMove2 st) := runtimeCode_setReg (runtimeCode_setIp code1 _) _ _
  have code3 : RuntimeCodeLoaded (gcMove3 st) := runtimeCode_setReg (runtimeCode_setReg (runtimeCode_setIp code2 _) _ _) _ _
  have ip1 : (gcMove1 st).ip = 465 := by
    rw [gcMove1, execute_repMovsb]
    change st.ip + 2 = 465
    rw [entry]
    rfl
  have ip2 : (gcMove2 st).ip = 467 := by
    change (gcMove1 st).ip + 2 = 467
    rw [ip1]
    rfl
  have ip3 : (gcMove3 st).ip = 468 := by
    change (gcMove2 st).ip + 1 = 468
    rw [ip2]
    rfl
  exact .succ (gc_rep_runtime_step loaded entry)
    (.succ (step_runtime_loaded code1 465 ip1 (by decide) (by decide))
      (.succ (step_runtime_window code2 467 1 ip2 (by decide) (by decide) (by intro suffix; cases suffix <;> rfl))
        (.succ (runtime_final_ret_step code3 ip3) (.zero _))))


/-- The stage after recursive GC and the byte-count phase have different CX
roles. Their memory/DS agreement carries the staged fields across that phase;
actual REP and MOV CX,DI then establish the compacted machine heap. -/
theorem gc_move_machineHeap {before st : State} {h : Heap} {mark base count : Nat}
    (heap : StagedHeap before h mark base (base + count)) (closed : OldClosed h mark)
    (memory : st.memory = before.memory) (ds : st.segments .ds = before.segments .ds)
    (es : st.segments .es = 0x7c0) (forward : st.flags.direction = false)
    (si : st.regs .si = encodeCell base) (di : st.regs .di = encodeCell mark)
    (cx : st.regs .cx = BitVec.ofNat 16 (4 * count)) :
    MachineHeap (gcMove4 st) (C.compactHeap h mark base count) (mark + count) := by
  have order : mark ≤ base := heap.order
  have capacity : base + count < 8192 := heap.capacity
  have dsBoot : st.segments .ds = 0x7c0 := ds.trans heap.ds
  have siNat : (st.regs .si).toNat = 32768 + 4 * base := by
    rw [si, encodeCell_toNat (by omega)]
  have diNat : (st.regs .di).toNat = 32768 + 4 * mark := by
    rw [di, encodeCell_toNat (by omega)]
  have cxNat : (st.regs .cx).toNat = 4 * count := by
    rw [cx]
    simp only [BitVec.toNat_ofNat]
    omega
  have sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536 := by
    rw [siNat, cxNat]
    omega
  have destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536 := by
    rw [diNat, cxNat]
    omega
  have outMemory : (gcMove4 st).memory = forwardCopyBytes (4 * count) before.memory
      (physical 0x7c0 (encodeCell mark)) (physical 0x7c0 (encodeCell base)) := by
    change (execute .repMovsb 2 st).memory = _
    rw [execute_repMovsb]
    change (repMovsbData st).memory = _
    rw [repMovsbData, repMovsbLoop_memory _ st forward dsBoot es sourceBound destinationBound,
      cxNat, di, si, memory]
  have outDs : (gcMove4 st).segments .ds = before.segments .ds := by
    change (execute .repMovsb 2 st).segments .ds = _
    rw [execute_repMovsb]
    change (repMovsbData st).segments .ds = _
    rw [repMovsbData_segments, ds]
  have outFrontier : (gcMove4 st).regs .cx = encodeCell (mark + count) := by
    change (execute .repMovsb 2 st).regs .di = _
    exact (gc_rep_registers forward order capacity si di cx).2.1
  exact machineHeap_of_gc_forward_move heap closed outDs outFrontier outMemory


private theorem repMovsbLoop_other_reg (count : Nat) (st : State) (r : Reg)
    (si : r ≠ .si) (di : r ≠ .di) (cx : r ≠ .cx) :
    (repMovsbLoop count st).regs r = st.regs r := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih =>
    change (repMovsbLoop n (setReg (movsbData st) .cx (st.regs .cx - 1))).regs r = _
    rw [ih]
    simp only [setReg, if_neg cx, movsbData, if_neg di, if_neg si, setMemory]

/-- REP's data action preserves AX and SP independently of copy length and DF. -/
theorem gc_rep_ax_sp (st : State) :
    (execute .repMovsb 2 st).regs .ax = st.regs .ax ∧
    (execute .repMovsb 2 st).regs .sp = st.regs .sp := by
  rw [execute_repMovsb]
  exact ⟨repMovsbLoop_other_reg _ st .ax (by decide) (by decide) (by decide),
    repMovsbLoop_other_reg _ st .sp (by decide) (by decide) (by decide)⟩

/-- POP DX restores the saved environment word and RET uses the original caller
return word. Both reads are derived from REP's actual low-memory frame, while
SP arithmetic is bounded to exclude offset wrap. -/
theorem gc_move_return {st : State} (forward : st.flags.direction = false)
    (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (heapDestination : 32768 ≤ (st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536)
    (stackBound : (st.regs .sp).toNat + 3 < 32768) :
    (gcMove4 st).ip = loadWord st .ss (st.regs .sp + 2) ∧
    (gcMove4 st).regs .dx = loadWord st .ss (st.regs .sp) ∧
    (gcMove4 st).regs .sp = st.regs .sp + 4 ∧
    (gcMove4 st).regs .ax = st.regs .ax := by
  have sp1 : (gcMove1 st).regs .sp = st.regs .sp := (gc_rep_ax_sp st).2
  have sp2 : (gcMove2 st).regs .sp = st.regs .sp := sp1
  have sp3 : (gcMove3 st).regs .sp = st.regs .sp + 2 := by
    change (gcMove2 st).regs .sp + 2 = _
    rw [sp2]
  have segments2 : (gcMove2 st).segments = st.segments := by
    change (gcMove1 st).segments = st.segments
    rw [gcMove1, execute_repMovsb]
    exact repMovsbData_segments st
  have segments3 : (gcMove3 st).segments = st.segments := segments2
  have memory2 : (gcMove2 st).memory = (gcMove1 st).memory := rfl
  have memory3 : (gcMove3 st).memory = (gcMove1 st).memory := rfl
  have savedDx := gc_rep_stack_word forward ds es ss heapDestination sourceBound destinationBound
    (st.regs .sp) (by omega)
  have plusTwo : (st.regs .sp + 2).toNat = (st.regs .sp).toNat + 2 := by
    simp only [BitVec.toNat_add, show (2 : Word).toNat = 2 from by decide]
    omega
  have savedReturn := gc_rep_stack_word forward ds es ss heapDestination sourceBound destinationBound
    (st.regs .sp + 2) (by rw [plusTwo]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change loadWord (gcMove3 st) .ss ((gcMove3 st).regs .sp) = _
    rw [sp3]
    change read16 (gcMove3 st).memory (physical ((gcMove3 st).segments .ss) (st.regs .sp + 2)) = _
    rw [memory3, segments3]
    simpa only [gcMove1, loadWord, execute_repMovsb, setIp, repMovsbData_segments] using savedReturn
  · change loadWord (gcMove2 st) .ss ((gcMove2 st).regs .sp) = _
    rw [sp2]
    change read16 (gcMove2 st).memory (physical ((gcMove2 st).segments .ss) (st.regs .sp)) = _
    rw [memory2, segments2]
    simpa only [gcMove1, loadWord, execute_repMovsb, setIp, repMovsbData_segments] using savedDx
  · change (gcMove3 st).regs .sp + 2 = _
    rw [sp3]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, show (2 : Word).toNat = 2 from by decide,
      show (4 : Word).toNat = 4 from by decide]
    omega
  · change (gcMove1 st).regs .ax = _
    exact (gc_rep_ax_sp st).1

end SectorLisp.X86

#print axioms SectorLisp.X86.execute_repMovsb
#print axioms SectorLisp.X86.intern_rep_decode
#print axioms SectorLisp.X86.gc_rep_decode
#print axioms SectorLisp.X86.gc_rep_runtime_step
#print axioms SectorLisp.X86.repMovsbData_low_byte
#print axioms SectorLisp.X86.gc_rep_runtime_loaded
#print axioms SectorLisp.X86.gc_rep_stack_word

#print axioms SectorLisp.X86.gc_rep_registers
#print axioms SectorLisp.X86.gc_move_runtime_steps

#print axioms SectorLisp.X86.gc_move_machineHeap

#print axioms SectorLisp.X86.gc_rep_ax_sp
#print axioms SectorLisp.X86.gc_move_return
