import SectorLisp.X86.GcCallPrelude
import SectorLisp.X86.GcMoveSetup
import SectorLisp.X86.CoreStackPrefix

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

private theorem pieces_word_add_sub_cancel (x y : Word) : x+y-y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

private theorem pieces_plus_two_bound (sp : Word) : (sp+2).toNat≤sp.toNat+2 := by
  have bound := sp.isLt
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_add,two]
  omega

/-- The four actual448 entry instructions have input SP at most original+2.
The original staged-heap/code/entry posts and resource premises are retained. -/
theorem gc_call_stack_prefix {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 448) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    CoreStackPrefix ((st.regs .sp).toNat+2) 4 st (gcCall4 st) ∧ StagedHeap (gcCall4 st) h mark base next ∧
    RuntimeCodeLoaded (gcCall4 st) ∧ (gcCall4 st).ip = 304 := by
  have ip1 : (gcCall1 st).ip = 449 := by
    change st.ip+1=449; rw [entry]; rfl
  have ip2 : (gcCall2 st).ip = 451 := by
    change (gcCall1 st).ip+2=451; rw [ip1]; rfl
  have ip3 : (gcCall3 st).ip = 452 := by
    change (gcCall2 st).ip+1=452; rw [ip2]; rfl
  have ip4 : (gcCall4 st).ip = 304 := by
    change (gcCall3 st).ip+3+BitVec.ofNat 16 0xff69=304
    rw [ip3]; rfl
  have stage1 : StagedHeap (gcCall1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have stage2 : StagedHeap (gcCall2 st) h mark base next := stagedHeap_frame stage1 rfl rfl rfl
  have stage3 : StagedHeap (gcCall3 st) h mark base next := stagedHeap_frame stage2 rfl rfl rfl
  have code1 : RuntimeCodeLoaded (gcCall1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcCall2 st) := loaded
  have code3 : RuntimeCodeLoaded (gcCall3 st) := loaded
  have callSp : (gcCall3 st).regs .sp-2=st.regs .sp := by
    change ((st.regs .sp)+2)-2=st.regs .sp
    exact pieces_word_add_sub_cancel _ _
  have layout : StackWordLayout (gcCall3 st) ((gcCall3 st).regs .sp-2) := by
    rw [callSp]
    exact ⟨cs,ss,lower,by omega⟩
  have stage4 := call_stagedHeap stage3 layout (BitVec.ofNat 16 0xff69) 3
  have code4 := call_runtime_loaded code3 layout (BitVec.ofNat 16 0xff69) 3
  have sp1 : (gcCall1 st).regs .sp=st.regs .sp+2 := rfl
  have sp2 : (gcCall2 st).regs .sp=st.regs .sp+2 := rfl
  have sp3 : (gcCall3 st).regs .sp=st.regs .sp+2 := rfl
  have bound1 : ((gcCall1 st).regs .sp).toNat≤(st.regs .sp).toNat+2 := by rw [sp1]; exact pieces_plus_two_bound _
  have bound2 : ((gcCall2 st).regs .sp).toNat≤(st.regs .sp).toNat+2 := by rw [sp2]; exact pieces_plus_two_bound _
  have bound3 : ((gcCall3 st).regs .sp).toNat≤(st.regs .sp).toNat+2 := by rw [sp3]; exact pieces_plus_two_bound _
  exact ⟨.succ (by omega) (step_runtime_loaded loaded 448 entry (by decide) (by decide))
    (.succ bound1 (step_runtime_loaded code1 449 ip1 (by decide) (by decide))
      (.succ bound2 (step_runtime_loaded code2 451 ip2 (by decide) (by decide))
        (.succ bound3 (step_runtime_loaded code3 452 ip3 (by decide) (by decide)) (.zero _)))),stage4,code4,ip4⟩

/-- Four real455 count-preparation inputs retain the original SP ceiling. -/
theorem gc_move_prep_stack_prefix {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip=455)
    :
    CoreStackPrefix (st.regs .sp).toNat 4 st (gcMovePrep4 st) ∧
    RuntimeCodeLoaded (gcMovePrep4 st) ∧ (gcMovePrep4 st).ip=463 := by
  have ip1 : (gcMovePrep1 st).ip=457 := by
    change st.ip+2=457
    rw [entry]
    rfl
  have ip2 : (gcMovePrep2 st).ip=459 := by
    change (byteAluData (setIp (gcMovePrep1 st) ((gcMovePrep1 st).ip+2)) .add .dl
      (readByteOperand (gcMovePrep1 st) (.reg .dl))).ip=459
    rw [byteAlu_ip]
    change (gcMovePrep1 st).ip+2=459
    rw [ip1]
    rfl
  have ip3 : (gcMovePrep3 st).ip=461 := by
    change (gcMovePrep2 st).ip+2=461
    rw [ip2]
    rfl
  have ip4 : (gcMovePrep4 st).ip=463 := by
    change (byteAluData (setIp (gcMovePrep3 st) ((gcMovePrep3 st).ip+2)) .cmp .al
      (BitVec.ofNat 8 0)).ip=463
    rw [byteAlu_ip]
    change (gcMovePrep3 st).ip+2=463
    rw [ip3]
    rfl
  have code1 : RuntimeCodeLoaded (gcMovePrep1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcMovePrep2 st) := loaded
  have code3 : RuntimeCodeLoaded (gcMovePrep3 st) := loaded
  have code4 : RuntimeCodeLoaded (gcMovePrep4 st) := loaded
  have sp1 : (gcMovePrep1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcMovePrep2 st).regs .sp=st.regs .sp := rfl
  have sp3 : (gcMovePrep3 st).regs .sp=st.regs .sp := rfl
  exact ⟨.succ (Nat.le_refl _) (step_runtime_loaded loaded 455 entry (by decide) (by decide))
    (.succ (by change ((gcMovePrep1 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp1]; exact Nat.le_refl _)
      (step_runtime_loaded code1 457 ip1 (by decide) (by decide))
      (.succ (by change ((gcMovePrep2 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp2]; exact Nat.le_refl _)
        (step_runtime_loaded code2 459 ip2 (by decide) (by decide))
        (.succ (by change ((gcMovePrep3 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp3]; exact Nat.le_refl _)
          (step_runtime_loaded code3 461 ip3 (by decide) (by decide)) (.zero _)))),code4,ip4⟩

/-- REP/MOV retain SP and POP has SP at most original+2 before final RET.
The Nat bound is valid even for a wrapping increment; caller resources are
still required for the complete tail return word and endpoint arithmetic. -/
theorem gc_move_relocation_stack_prefix {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip=463)
    (forward : st.flags.direction=false)
    (cs : st.segments .cs=0x7c0) (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (heapDestination : 32768≤(st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536) :
    CoreStackPrefix ((st.regs .sp).toNat+2) 4 st (gcMove4 st) := by
  have code1 : RuntimeCodeLoaded (gcMove1 st) :=
    gc_rep_runtime_loaded loaded forward cs ds es heapDestination sourceBound destinationBound
  have code2 : RuntimeCodeLoaded (gcMove2 st) := runtimeCode_setReg (runtimeCode_setIp code1 _) _ _
  have code3 : RuntimeCodeLoaded (gcMove3 st) := runtimeCode_setReg (runtimeCode_setReg (runtimeCode_setIp code2 _) _ _) _ _
  have ip1 : (gcMove1 st).ip=465 := by
    rw [gcMove1,execute_repMovsb]
    change st.ip+2=465
    rw [entry]
    rfl
  have ip2 : (gcMove2 st).ip=467 := by
    change (gcMove1 st).ip+2=467
    rw [ip1]
    rfl
  have ip3 : (gcMove3 st).ip=468 := by
    change (gcMove2 st).ip+1=468
    rw [ip2]
    rfl
  have sp1 : (gcMove1 st).regs .sp=st.regs .sp := (gc_rep_ax_sp st).2
  have sp2 : (gcMove2 st).regs .sp=st.regs .sp := by
    change (gcMove1 st).regs .sp=st.regs .sp
    exact sp1
  have sp3 : (gcMove3 st).regs .sp=st.regs .sp+2 := by
    change (gcMove2 st).regs .sp+2=st.regs .sp+2
    rw [sp2]
  have bound1 : ((gcMove1 st).regs .sp).toNat≤(st.regs .sp).toNat+2 := by rw [sp1]; omega
  have bound2 : ((gcMove2 st).regs .sp).toNat≤(st.regs .sp).toNat+2 := by rw [sp2]; omega
  have bound3 : ((gcMove3 st).regs .sp).toNat≤(st.regs .sp).toNat+2 := by rw [sp3]; exact pieces_plus_two_bound _
  exact .succ (by omega) (gc_rep_runtime_step loaded entry)
    (.succ bound1 (step_runtime_loaded code1 465 ip1 (by decide) (by decide))
      (.succ bound2 (step_runtime_window code2 467 1 ip2 (by decide) (by decide)
        (by intro suffix; cases suffix <;> rfl))
        (.succ bound3 (runtime_final_ret_step code3 ip3) (.zero _))))

/-- Real complete455 eight-instruction tail with input-SP ceiling original+2.
All original heap/caller-IP/DX/SP/AX posts and initial premises are retained.
Outer collection must combine the body and prelude prefixes at its own ceiling. -/
theorem gc_move_tail_stack_prefix {st : State} {h : Heap} {mark base count : Nat}
    (heap : StagedHeap st h mark base (base + count)) (closed : OldClosed h mark)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 455)
    (cs : st.segments .cs = 0x7c0) (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (forward : st.flags.direction = false)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark)
    (stack : (st.regs .sp).toNat + 3 < 32768) :
    CoreStackPrefix ((st.regs .sp).toNat+2) 8 st (gcMove4 (gcMovePrep4 st)) ∧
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
  obtain ⟨first, prepLoaded, prepEntry⟩ := gc_move_prep_stack_prefix loaded entry
  have second := gc_move_relocation_stack_prefix prepLoaded prepEntry prepForward prepCs prepDs prepEs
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
  have firstCovered := first.weaken (show (st.regs .sp).toNat≤(st.regs .sp).toNat+2 from by omega)
  have secondCovered : CoreStackPrefix ((st.regs .sp).toNat+2) 4 prep (gcMove4 prep) := by
    change CoreStackPrefix ((prep.regs .sp).toNat+2) 4 prep (gcMove4 prep) at second
    rw [prepSp] at second
    exact second
  exact ⟨firstCovered.append secondCovered, outHeap, returnIp.trans returnWord,
    savedEnvironment.trans envWord, by rw [outSp, prepSp], outAx.trans prepAx⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_call_stack_prefix
#print axioms SectorLisp.X86.gc_move_prep_stack_prefix
#print axioms SectorLisp.X86.gc_move_relocation_stack_prefix
#print axioms SectorLisp.X86.gc_move_tail_stack_prefix
