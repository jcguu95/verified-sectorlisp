import SlispCompiler.Correctness.FullImageResourceEntry

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-- Common full-image call contract with code and data segments kept
distinct.  It records the compiler's native bytes and post-patch runtime view;
it deliberately does not coerce either one to the historical unpatched
`RuntimeCodeLoaded` contract. -/
structure FullImageCallPre (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop where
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
  environmentWord : machine.regs .dx = encodePtr environment
  environmentBound : PtrInHeap semantic.eval.data.next environment

/-- The native full-image Eval entry exposes its procedure-independent call
contract without changing code provenance or segment identities. -/
theorem FullImageEvalEntry.toFullImageCallPre {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat}
    (entry : FullImageEvalEntry image semantic machine limit reserve) :
    FullImageCallPre image semantic machine limit reserve
      image.initialEnvironment :=
  ⟨entry.representation, entry.room, entry.nativeCode, entry.runtimeWrites,
    entry.patchedRuntime, entry.codeSegment, entry.dataSegment,
    entry.stackSegment, entry.extraSegment, entry.bx, entry.direction,
    entry.environmentWord, entry.environmentBound⟩

/-- A control-only frame transports the common full-image call contract once
the caller has separately proved preservation of both executable byte views.
No unpatched-code premise is manufactured. -/
theorem fullImageCallPre_control_frame {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before out : State}
    {limit parentReserve childReserve : Nat} {environment : Ptr}
    (parent : FullImageCallPre image semantic before limit parentReserve environment)
    (representation : RuntimeSpareRep semantic out limit)
    (room : RuntimeStackRoom semantic out limit childReserve)
    (nativeCode : CodeBytesLoaded image out)
    (runtimeWrites : RuntimePatchesLoaded image out)
    (patchedRuntime : PatchedRuntimeCodeLoaded image out)
    (segments : out.segments = before.segments)
    (bx : out.regs .bx = before.regs .bx)
    (direction : out.flags.direction = before.flags.direction)
    (environmentWord : out.regs .dx = before.regs .dx) :
    FullImageCallPre image semantic out limit childReserve environment :=
  ⟨representation, room, nativeCode, runtimeWrites, patchedRuntime,
    (congrFun segments .cs).trans parent.codeSegment,
    (congrFun segments .ds).trans parent.dataSegment,
    (congrFun segments .ss).trans parent.stackSegment,
    (congrFun segments .es).trans parent.extraSegment,
    bx.trans parent.bx, direction.trans parent.direction,
    environmentWord.trans parent.environmentWord, parent.environmentBound⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageEvalEntry.toFullImageCallPre
#print axioms SlispCompiler.Correctness.fullImageCallPre_control_frame
