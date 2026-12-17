import SlispCompiler.Correctness.CertifiedRunResources
import SlispCompiler.Correctness.FullNativeEntry
import SlispCompiler.Correctness.FullPatchedRuntime

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-- Everything supplied by certified semantic resources at the actual compiler
    input state, before executing the native near CALL.  This deliberately does
    not call the state a runtime entry: the full image uses native code at a
    distinct code segment, and the CALL has not yet transported stack room or
    representation to label 4. -/
structure FullImagePreEntryResources (image : Image)
    (input output : AssemblyConcrete.RuntimeEvalState) (before : State)
    (world : BiosWorld) (limit reserve : Nat) (result : Ptr)
    (events : List BiosEvent) : Prop where
  firstReturn : RuntimeEvalFirstReturnGoal input output limit reserve
    image.sourceRoot image.initialEnvironment result events
  observed : RuntimeEvalObservedGoal input output limit reserve
    image.sourceRoot image.initialEnvironment result events
  semantic : AssemblyLisp.CarFirst.Eval
    (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
    input.eval image.sourceRoot image.initialEnvironment output.eval result events
  representation : RuntimeSpareRep input before limit
  room : RuntimeStackRoom input before limit reserve
  recursive : RuntimeRecursiveInvariant input
  externalWorld : input.eval.world = world

/-- `CertifiedRunResources` and `InitialImageRep` discharge the complete
    semantic/resource side at the genuine loader state.  No machine cost bound
    or native/patched execution is inferred here. -/
theorem certifiedRunResources_fullImagePreEntry
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {world : BiosWorld}
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world) :
    FullImagePreEntryResources image input resources.output before world
      resources.limit resources.reserve resources.result resources.events := by
  obtain ⟨firstReturn,observed,semantic⟩ :=
    certifiedRunResources_semanticFirstReturn resources
  exact ⟨firstReturn,observed,semantic,
    resources.runtimeSpareRep initial,resources.room,resources.recursive,
    initial.externalWorld⟩

/-- The explicit two-byte entry headroom is exactly sufficient for a native
    CALL state whose stack pointer is two bytes below the certified input. -/
theorem CertifiedRunResources.entryRoom_of_sp_sub_two
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before after : State}
    (resources : CertifiedRunResources image reader printer input before)
    (stack : after.regs .sp = before.regs .sp-2) :
    RuntimeStackRoom input after resources.limit resources.reserve := by
  apply runtime_stack_room_child resources.entryHeadroom (offset := 2)
  · omega
  · simpa using stack
  · rfl

/-- Specialization to the concrete compiler native CALL.  This transports only
    stack room; memory representation and loaded-byte frames remain separate
    obligations. -/
theorem CertifiedRunResources.nativeEntryAfterCall_room
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    (resources : CertifiedRunResources image reader printer input before) :
    RuntimeStackRoom input (nativeEntryAfterCall image before)
      resources.limit resources.reserve := by
  exact resources.entryRoom_of_sp_sub_two
    (nativeEntryAfterCall_registers (image := image) (machine := before)).2.2

/-- Machine contract required at the native label-4 body.  It uses the actual
    compiler-selected segments and patched bytes rather than the historical
    `RuntimeEvalEntry`, whose fixed CS, IP and unpatched-code fields do not hold
    for a full image. -/
structure FullImageEvalEntry (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (machine : State)
    (limit reserve : Nat) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  room : RuntimeStackRoom semantic machine limit reserve
  nativeCode : CodeBytesLoaded image machine
  runtimeWrites : RuntimePatchesLoaded image machine
  patchedRuntime : PatchedRuntimeCodeLoaded image machine
  entry : machine.ip = BitVec.ofNat 16 (image.entry+13)
  codeSegment : machine.segments .cs = BitVec.ofNat 16 image.executionSegment
  dataSegment : machine.segments .ds = BitVec.ofNat 16 image.layout.segment
  stackSegment : machine.segments .ss = BitVec.ofNat 16 image.layout.segment
  extraSegment : machine.segments .es = BitVec.ofNat 16 image.layout.segment
  rootWord : machine.regs .ax = encodePtr image.sourceRoot
  environmentWord : machine.regs .dx = encodePtr image.initialEnvironment
  bx : machine.regs .bx = BitVec.ofNat 16 2
  direction : machine.flags.direction = false
  returnAddress : loadWord machine .ss (machine.regs .sp) =
    BitVec.ofNat 16 image.exit
  rootBound : PtrInHeap semantic.eval.data.next image.sourceRoot
  environmentBound : PtrInHeap semantic.eval.data.next image.initialEnvironment

/-- Acceptance target for the first genuinely missing full-image refinement.
    A proof must construct the actual native/patched execution; it may consume
    the semantic first-return certificate, but cannot use that certificate as a
    machine trace or as a bound on the trace length. -/
def FullImageEvalFirstReturnCorrect : Prop :=
  ∀ {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {initialMachine entryMachine : State} {world : BiosWorld} {limit reserve : Nat}
    {result : Ptr} {events : List BiosEvent},
    FullImagePreEntryResources image input output initialMachine world
      limit reserve result events →
    FullImageEvalEntry image input entryMachine limit reserve →
    MachineReachesExit image entryMachine world output result events

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.certifiedRunResources_fullImagePreEntry
#print axioms SlispCompiler.Correctness.CertifiedRunResources.entryRoom_of_sp_sub_two
#print axioms SlispCompiler.Correctness.CertifiedRunResources.nativeEntryAfterCall_room
