import SlispCompiler.Correctness.FullImageApplyCarBiosEvents
import SectorLisp.X86.RuntimeResourceBudget

/- The genuine source CAR rule supplies both fetches, result and observations.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem runtime_apply_car_symbol {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.car) : symbol=34 := by
  by_cases same : symbol=34
  · exact same
  · simp [AssemblyLisp.builtinKind,same] at kind
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction

theorem runtime_apply_car_source_fields
    {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom 34) arguments
      localEnvironment output result observations sourceReserve) :
    ∃ first rest other, AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      AssemblyLisp.fetch semantic.eval first=some (result,other) ∧
      output=semantic ∧ observations=[] ∧ sourceReserve=16 := by
  cases source with
  | car kind cell second => exact ⟨_,_,_,cell,second,rfl,rfl,rfl⟩
  | resolve kind lookup child => simp [AssemblyLisp.builtinKind] at kind
  | atom kind cell => simp [AssemblyLisp.builtinKind] at kind
  | eq kind cell second => simp [AssemblyLisp.builtinKind] at kind
  | cons kind cell second capacity => simp [AssemblyLisp.builtinKind] at kind
  | cdr kind cell second => simp [AssemblyLisp.builtinKind] at kind
  | read kind cell fit bounds => simp [AssemblyLisp.builtinKind] at kind
  | print kind cell fit => simp [AssemblyLisp.builtinKind] at kind

theorem fullCompile_apply_car_source_bios_events
    (effects : AssemblyLisp.PrimitiveEffects) (world : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.car)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    AssemblyLisp.Apply effects semantic.eval (.atom symbol) arguments localEnvironment output.eval result observations ∧
    sourceReserve=16 ∧
    ∃ first rest other final events,
      AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧ AssemblyLisp.fetch semantic.eval first=some (result,other) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch world world observations ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  refine ⟨SectorLisp.X86.runtime_apply_resource_budget_semantics source,?_⟩
  have symbol34 := runtime_apply_car_symbol kind
  subst symbol
  obtain ⟨first,rest,other,cell,second,sameState,noObservations,sourceSize⟩ := runtime_apply_car_source_fields source
  subst output
  subst observations
  obtain ⟨final,events,run,cpu,core,bios,resultWord,resultBound,returned,stack,common,loaded,words,quietFinal⟩ :=
    fullCompile_apply_car_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data cell second
      operatorWord argumentWord entry upper platform quiet
  exact ⟨.car (by decide) cell second,sourceSize,first,rest,other,final,events,cell,second,
    run,cpu,core,bios,resultWord,resultBound,returned,stack,common,loaded,words,quietFinal⟩
end SlispCompiler.Correctness
