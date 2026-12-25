import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageApplyAtomSourceBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_apply_atom_source_keyboard_bios_events
    (effects : AssemblyLisp.PrimitiveEffects) (world : SectorLisp.X86.BiosWorld)
    (dispatchAuxiliary testAuxiliary xorAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.atom)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    AssemblyLisp.Apply effects semantic.eval (.atom symbol) arguments localEnvironment output.eval result observations ∧
    sourceReserve=16 ∧
    ∃ first rest final events,
      AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧ result=AssemblyLisp.atomResult first ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 10 before.bus.machine.arch final.bus.machine.arch world world observations ∧
      final.bus.machine.arch=SectorLisp.X86.applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  refine ⟨SectorLisp.X86.runtime_apply_resource_budget_semantics source,?_⟩
  have symbol50 := runtime_apply_atom_symbol kind
  subst symbol
  obtain ⟨first,rest,cell,sameState,sameResult,noObservations,sourceSize⟩ := runtime_apply_atom_source_fields source
  subst output
  subst result
  subst observations
  obtain ⟨sourceApply,final,events,run,cpu,core,bios,arch,result,returned,stack,common,loaded,words,quietFinal⟩ :=
    fullCompile_apply_atom_total_bios_events effects world dispatchAuxiliary testAuxiliary xorAuxiliary profiles haltProfile waitProfile
      compiled pre data cell operatorWord argumentWord entry upper platform quiet
  have resultBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (AssemblyLisp.atomResult first) := by
    cases first with
    | atom symbol => change 4<32768;decide
    | cell address => change 0<32768;decide
  exact ⟨sourceApply,sourceSize,first,rest,final,events,cell,rfl,run,cpu,core,bios,arch,result,resultBound,returned,stack,common,loaded,words,quietFinal,stub.memory_frame ((congrArg SectorLisp.X86.State.memory arch).trans (SectorLisp.X86.apply_atom_memory dispatchAuxiliary testAuxiliary xorAuxiliary before.bus.machine.arch)),keyboard.memory_frame ((congrArg SectorLisp.X86.State.memory arch).trans (SectorLisp.X86.apply_atom_memory dispatchAuxiliary testAuxiliary xorAuxiliary before.bus.machine.arch))⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_atom_source_keyboard_bios_events
