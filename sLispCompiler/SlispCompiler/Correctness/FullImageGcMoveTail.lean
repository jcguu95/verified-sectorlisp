import SlispCompiler.Correctness.FullImageGcMoveSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

private theorem gcMove4_memory (st : State) :
    (gcMove4 st).memory=(execute .repMovsb 2 st).memory := rfl

private theorem gcMove_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle)
    (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction n generalizing st with
  | zero => cases first; simpa only [Nat.zero_add] using second
  | succ n ih =>
    cases first with
    | succ instruction tail =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 m] using
        ArchitectureCore.Steps.succ instruction (ih tail)

private theorem gcMovePrep4_ip {st : State} (entry : st.ip=455) :
    (gcMovePrep4 st).ip=463 := by
  have ip1 : (gcMovePrep1 st).ip=457 := by change st.ip+2=457; rw [entry]; rfl
  have ip2 : (gcMovePrep2 st).ip=459 := by
    change (byteAluData (setIp (gcMovePrep1 st) ((gcMovePrep1 st).ip+2)) .add .dl
      (readByteOperand (gcMovePrep1 st) (.reg .dl))).ip=459
    rw [byteAlu_ip]; change (gcMovePrep1 st).ip+2=459; rw [ip1]; rfl
  have ip3 : (gcMovePrep3 st).ip=461 := by
    change (gcMovePrep2 st).ip+2=461; rw [ip2]; rfl
  change (gcMovePrep4 st).ip=463
  change (byteAluData (setIp (gcMovePrep3 st) ((gcMovePrep3 st).ip+2))
    .cmp .al (BitVec.ofNat 8 0)).ip=463
  rw [byteAlu_ip]
  change (gcMovePrep3 st).ip+2=463; rw [ip3]; rfl

attribute [local irreducible] gcMovePrep4 gcMove4

/-- Actual full-image relocation from raw455 to its caller, including the
compacted heap and every executable/static-data view. CS stays relocated;
REP's finite destination supplies all write frames. -/
theorem fullCompile_gc_move_tail {text : String} {image : Image} {st : State}
    {h : Heap} {mark base count : Nat}
    (compiled : Full.compile text=.ok image)
    (heap : StagedHeap st h mark base (base+count)) (closed : OldClosed h mark)
    (runtime : RuntimePatchesLoaded image st) (code : CodeBytesLoaded image st)
    (data : DataBytesLoaded image st)
    (entry : st.ip=455)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (es : st.segments .es=0x7c0) (ss : st.segments .ss=0x7c0)
    (forward : st.flags.direction=false)
    (si : st.regs .si=encodeCell base) (dx : st.regs .dx=encodeCell mark)
    (stack : (st.regs .sp).toNat+3<32768)
    (initialBound : image.initialHeap.size ≤ mark) :
    let out := gcMove4 (gcMovePrep4 st)
    ArchitectureCore.Steps 8 st out ∧
    MachineHeap out (C.compactHeap h mark base count) (mark+count) ∧
    RuntimePatchesLoaded image out ∧ CodeBytesLoaded image out ∧
    DataBytesLoaded image out ∧
    out.ip=loadWord st .ss (st.regs .sp+2) ∧
    out.regs .dx=loadWord st .ss (st.regs .sp) ∧
    out.regs .sp=st.regs .sp+4 ∧ out.regs .ax=st.regs .ax ∧
    out.segments=st.segments ∧ out.flags.direction=st.flags.direction := by
  dsimp only
  let prep := gcMovePrep4 st
  have memory : prep.memory=st.memory := gc_move_prep_memory st
  have segments : prep.segments=st.segments := gc_move_prep_segments st
  have prepCs : prep.segments .cs=BitVec.ofNat 16 image.executionSegment := by
    rw [segments]; exact cs
  have prepDs : prep.segments .ds=0x7c0 := by rw [segments]; exact heap.ds
  have prepEs : prep.segments .es=0x7c0 := by rw [segments]; exact es
  have prepSs : prep.segments .ss=0x7c0 := by rw [segments]; exact ss
  have prepForward : prep.flags.direction=false :=
    (gc_move_prep_direction st).trans forward
  have prepSi : prep.regs .si=encodeCell base :=
    (gc_move_prep_reg_frame st .si (by decide) (by decide) (by decide)).trans si
  have prepDi : prep.regs .di=encodeCell mark := (gc_move_prep_di_cx st).1.trans dx
  have prepCx : prep.regs .cx=BitVec.ofNat 16 (4*count) := gc_move_prep_count heap si
  have prepSp : prep.regs .sp=st.regs .sp :=
    gc_move_prep_reg_frame st .sp (by decide) (by decide) (by decide)
  have prepAx : prep.regs .ax=st.regs .ax :=
    gc_move_prep_reg_frame st .ax (by decide) (by decide) (by decide)
  have capacity := heap.capacity
  have order := heap.order
  have countNat : (prep.regs .cx).toNat=4*count := by
    rw [prepCx]; simp only [BitVec.toNat_ofNat]; omega
  have siNat : (prep.regs .si).toNat=32768+4*base := by
    rw [prepSi,encodeCell_toNat (by omega)]
  have diNat : (prep.regs .di).toNat=32768+4*mark := by
    rw [prepDi,encodeCell_toNat (by omega)]
  have sourceBound : (prep.regs .si).toNat+(prep.regs .cx).toNat<65536 := by
    rw [siNat,countNat]; omega
  have destinationBound : (prep.regs .di).toNat+(prep.regs .cx).toNat<65536 := by
    rw [diNat,countNat]; omega
  have heapDestination : 32768 ≤ (prep.regs .di).toNat := by rw [diNat]; omega
  have runtimePrep : RuntimePatchesLoaded image prep := by
    intro offset byte member; rw [memory]; exact runtime offset byte member
  have codePrep : CodeBytesLoaded image prep := by
    intro offset byte member; rw [memory]; exact code offset byte member
  have dataPrep : DataBytesLoaded image prep := by
    intro offset byte member; rw [memory]; exact data offset byte member
  have prepEntry : prep.ip=463 := gcMovePrep4_ip entry
  have trace := gcMove_append (fullCompile_gc_move_prep_steps compiled runtime cs entry)
    (fullCompile_gc_move_steps compiled runtimePrep prepCs prepEntry prepForward
      prepDs prepEs sourceBound destinationBound)
  have machine := gc_move_machineHeap heap closed memory (congrFun segments .ds)
    prepEs prepForward prepSi prepDi prepCx
  have runtimeRep := runtimePrep.fullImage_gc_rep compiled prepForward prepDs prepEs
    sourceBound destinationBound
  have codeRep := codePrep.fullImage_gc_rep compiled prepForward prepDs prepEs
    sourceBound destinationBound
  have dataRep := dataPrep.fullImage_gc_rep compiled prepForward prepDs prepEs
    order capacity prepSi prepDi prepCx initialBound
  have runtimeOut : RuntimePatchesLoaded image (gcMove4 prep) := by
    intro offset byte member; rw [gcMove4_memory]; exact runtimeRep offset byte member
  have codeOut : CodeBytesLoaded image (gcMove4 prep) := by
    intro offset byte member; rw [gcMove4_memory]; exact codeRep offset byte member
  have dataOut : DataBytesLoaded image (gcMove4 prep) := by
    intro offset byte member; rw [gcMove4_memory]; exact dataRep offset byte member
  obtain ⟨returned,environment,outSp,outAx⟩ := gc_move_return prepForward prepDs prepEs
    prepSs heapDestination sourceBound destinationBound (by rw [prepSp]; exact stack)
  have returnWord : loadWord prep .ss (prep.regs .sp+2)=
      loadWord st .ss (st.regs .sp+2) := by
    unfold loadWord; rw [memory,segments,prepSp]
  have envWord : loadWord prep .ss (prep.regs .sp)=loadWord st .ss (st.regs .sp) := by
    unfold loadWord; rw [memory,segments,prepSp]
  exact ⟨trace,machine,runtimeOut,codeOut,dataOut,returned.trans returnWord,
    environment.trans envWord,outSp.trans (congrArg (·+4) prepSp),outAx.trans prepAx,
    gc_move_segments st,gc_move_direction st⟩

#print axioms SlispCompiler.Correctness.fullCompile_gc_move_tail
end SlispCompiler.Correctness
