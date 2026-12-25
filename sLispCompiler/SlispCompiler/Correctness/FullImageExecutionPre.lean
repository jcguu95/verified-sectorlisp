import SlispCompiler.Correctness.FullImageCallPre

/- Program/heap/stack execution resources, independent of the current DX role.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
structure FullImageExecutionPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  room : RuntimeStackRoom semantic machine limit reserve
  nativeCode : CodeBytesLoaded image machine
  runtimeWrites : RuntimePatchesLoaded image machine
  patchedRuntime : PatchedRuntimeCodeLoaded image machine
  codeSegment : machine.segments .cs = BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds = BitVec.ofNat 16 image.layout.segment
  stackSegment : machine.segments .ss = BitVec.ofNat 16 image.layout.segment
  extraSegment : machine.segments .es = BitVec.ofNat 16 image.layout.segment
  bx : machine.regs .bx = BitVec.ofNat 16 2
  direction : machine.flags.direction = false

theorem fullImageExecutionPre_control_frame {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before out : State}
    {limit parentReserve childReserve : Nat}
    (parent : FullImageExecutionPre image semantic before limit parentReserve)
    (representation : RuntimeSpareRep semantic out limit)
    (room : RuntimeStackRoom semantic out limit childReserve)
    (nativeCode : CodeBytesLoaded image out)
    (runtimeWrites : RuntimePatchesLoaded image out)
    (patchedRuntime : PatchedRuntimeCodeLoaded image out)
    (segments : out.segments = before.segments)
    (bx : out.regs .bx = before.regs .bx)
    (direction : out.flags.direction = before.flags.direction) :
    FullImageExecutionPre image semantic out limit childReserve :=
  ⟨representation, room, nativeCode, runtimeWrites, patchedRuntime,
    (congrFun segments .cs).trans parent.codeSegment,
    (congrFun segments .ds).trans parent.dataSegment,
    (congrFun segments .ss).trans parent.stackSegment,
    (congrFun segments .es).trans parent.extraSegment,
    bx.trans parent.bx, direction.trans parent.direction⟩

theorem FullImageCallPre.toExecutionPre {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic machine limit reserve environment) : FullImageExecutionPre image semantic machine limit reserve :=
  ⟨pre.representation,pre.room,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩

theorem FullImageExecutionPre.toCallPre {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageExecutionPre image semantic machine limit reserve)
    (word : machine.regs .dx=encodePtr environment) (bound : PtrInHeap semantic.eval.data.next environment) :
    FullImageCallPre image semantic machine limit reserve environment :=
  ⟨pre.representation,pre.room,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction,word,bound⟩

end SlispCompiler.Correctness
