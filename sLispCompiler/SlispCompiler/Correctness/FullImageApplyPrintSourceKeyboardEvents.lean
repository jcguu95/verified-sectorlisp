import SlispCompiler.Correctness.FullImageApplyPrintSourceEmptyKeyboardEvents
import SlispCompiler.Correctness.FullImageApplyPrintSourceNonemptyKeyboardEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_apply_print_source_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (dispatchAuxiliary markerAuxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {worldAfter : SectorLisp.X86.BiosWorld}
    {before : InputControl.State Memory} {symbol limit sourceReserve spareReserve : Nat}
    {localEnvironment arguments result : Ptr} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.print) (argumentsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next arguments)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments) (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (observed : SectorLisp.X86.observeBiosEvents world observations=some worldAfter) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    sourceReserve=max 16 (policy.printReserve semantic arguments) ∧
    ∃ count final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world worldAfter observations ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments ∧
      FullImageReturnedExecutionPre image output final.bus.machine.arch limit (15904+sourceReserve+spareReserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ wordOffset : Word,(before.bus.machine.arch.regs .sp).toNat≤wordOffset.toNat → wordOffset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImagePrintDxRep output.eval.data.next (final.bus.machine.arch.regs .dx) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor := by
  by_cases empty : arguments=.atom 0
  · exact fullCompile_apply_print_source_empty_keyboard_events world dispatchAuxiliary markerAuxiliary testAuxiliary
      profiles haltProfile waitProfile compiled pre stub data keyboard source kind argumentsBound operatorWord argumentWord entry
      platform quiet empty observed
  · exact fullCompile_apply_print_source_nonempty_keyboard_events world dispatchAuxiliary markerAuxiliary testAuxiliary
      profiles haltProfile waitProfile compiled pre stub data keyboard source kind argumentsBound operatorWord argumentWord entry
      platform quiet empty observed
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_print_source_keyboard_events
