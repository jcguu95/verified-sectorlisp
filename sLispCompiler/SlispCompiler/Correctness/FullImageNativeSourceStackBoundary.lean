import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageNativeSourceHeaderTotalCpuBios

/- Actual source-header stack writes preserve the current boundary.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem FullImageStackBoundary.native_source_push {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic st limit reserve environment)
    (boundary : FullImageStackBoundary st) : FullImageStackBoundary (nativeSourceCellAfterPush st) := by
  have lower : 2 ≤ (st.regs .sp).toNat := by have := pre.room.lower;omega
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have ss : st.segments .ss = 0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have stored := boundary.stack_store pre.representation.runtime.evaluation.heap.ds ss
    (offset := st.regs .sp-2) (value := st.regs .si)
    (by rw [offset];have := pre.room.upper;omega)
  have memory : (nativeSourceCellAfterPush st).memory =
      (storeWord st .ss (st.regs .sp-2) (st.regs .si)).memory := rfl
  exact stored.readonly memory rfl

theorem nativeSourceMovePop_memory_segments (node : Nat) (st : State) :
    (nativeSourceMovePop node st).memory = st.memory ∧
    (nativeSourceMovePop node st).segments = st.segments := by
  simp only [nativeSourceMovePop,nativeSourceCellRejectPopInstruction,nativeSourceCellRejectTargetInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp]
  trivial

theorem nativeSourceSetIp_memory_segments (st : State) (target : Word) :
    (setIp st target).memory = st.memory ∧ (setIp st target).segments = st.segments :=
  ⟨rfl,rfl⟩

/-- All three header outcomes have exactly the same saved-SI memory write. -/
theorem nativeSourceHeaderFinal_memory_segments (head tail : Ptr) (node site reject : Nat) (st : State) :
    (nativeSourceHeaderFinal head tail node site reject st).memory = (nativeSourceCellAfterPush st).memory ∧
    (nativeSourceHeaderFinal head tail node site reject st).segments = st.segments := by
  have firstFrame := nativeSourceHeader5_memory_segments head st
  have secondFrame := nativeSourceCdr4_frame tail site reject (nativeSourceHeaderSecondStart head site st)
  have secondMemory : (nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site st)).memory =
      (nativeSourceCellAfterPush st).memory := secondFrame.1.trans firstFrame.1
  have secondSegments : (nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site st)).segments =
      st.segments := secondFrame.2.1.trans firstFrame.2.1
  cases first : (nativeSourceHeader4 head st).flags.zero
  · simp only [nativeSourceHeaderFinal,first,Bool.false_eq_true,ite_false]
    have jumpFrame := nativeSourceSetIp_memory_segments (nativeSourceHeader5 head st) (BitVec.ofNat 16 reject)
    exact ⟨jumpFrame.1.trans firstFrame.1,jumpFrame.2.trans firstFrame.2.1⟩
  · cases second : nativeSourceHeaderSecondZero head tail site st
    · simp only [nativeSourceHeaderFinal,first,second,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨secondMemory,secondSegments⟩
    · simp only [nativeSourceHeaderFinal,first,second,ite_true]
      have moveFrame := nativeSourceMovePop_memory_segments node
        (nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site st))
      exact ⟨moveFrame.1.trans secondMemory,moveFrame.2.trans secondSegments⟩

theorem FullImageStackBoundary.native_source_header {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic st limit reserve environment)
    (boundary : FullImageStackBoundary st) (head tail : Ptr) (node site reject : Nat) :
    FullImageStackBoundary (nativeSourceHeaderFinal head tail node site reject st) := by
  have frame := nativeSourceHeaderFinal_memory_segments head tail node site reject st
  exact (boundary.native_source_push compiled pre).readonly frame.1 frame.2

end SlispCompiler.Correctness
