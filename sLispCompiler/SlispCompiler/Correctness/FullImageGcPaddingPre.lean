import SlispCompiler.Correctness.FullImageCallPre

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86

/-- Resources at actual Apply return440. Apply may change DX, and padding
will double DL; GC requires no environment-word DX equality here. The saved
original environment is the real caller stack word, handled by GC's post. -/
structure FullImageGcPaddingPre (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (machine : State) (limit reserve : Nat) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  room : RuntimeStackRoom semantic machine limit reserve
  nativeCode : CodeBytesLoaded image machine
  runtimeWrites : RuntimePatchesLoaded image machine
  patchedRuntime : PatchedRuntimeCodeLoaded image machine
  codeSegment : machine.segments .cs = BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds = BitVec.ofNat 16 image.layout.segment
  stackSegment : machine.segments .ss = BitVec.ofNat 16 image.layout.segment
  extraSegment : machine.segments .es = BitVec.ofNat 16 image.layout.segment
  bx : machine.regs .bx = 2
  direction : machine.flags.direction = false

/-- A common call entry supplies these GC resources when it applies; the
GC-specific contract also admits actual Apply returns with changed DX. -/
theorem FullImageCallPre.toGcPaddingPre {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic machine limit reserve environment) :
    FullImageGcPaddingPre image semantic machine limit reserve :=
  ⟨pre.representation,pre.room,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,
    pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩

end SlispCompiler.Correctness
