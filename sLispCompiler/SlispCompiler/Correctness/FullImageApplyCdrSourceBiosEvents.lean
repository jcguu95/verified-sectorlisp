import SlispCompiler.Correctness.FullImageCdrReturnBiosEvents
import SlispCompiler.Correctness.FullImageApplyBuiltinSourceSelectionBiosEvents

/- All source CDR interval tags, real Apply334 and current source result/caller.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem runtime_apply_cdr_symbol_bound {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.cdr) : symbol<42 := by
  by_cases low : symbol<42
  · exact low
  · simp [AssemblyLisp.builtinKind,low] at kind
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction
    split at kind <;> try contradiction

theorem runtime_apply_cdr_source_fields
    {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.cdr) :
    ∃ first rest other, AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      AssemblyLisp.fetch semantic.eval first=some (other,result) ∧
      output=semantic ∧ observations=[] ∧ sourceReserve=16 := by
  cases source with
  | cdr selected cell second => exact ⟨_,_,_,cell,second,rfl,rfl,rfl⟩
  | resolve selected lookup child => simp_all
  | atom selected cell => simp_all
  | car selected cell second => simp_all
  | eq selected cell second => simp_all
  | cons selected cell second capacity => simp_all
  | read selected cell fit bounds => simp_all
  | print selected cell fit => simp_all

theorem fullCompile_apply_cdr_source_bios_events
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
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    AssemblyLisp.Apply effects semantic.eval (.atom symbol) arguments localEnvironment output.eval result observations ∧
    sourceReserve=16 ∧
    ∃ first rest other final events,
      AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧ AssemblyLisp.fetch semantic.eval first=some (other,result) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 17 before.bus.machine.arch final.bus.machine.arch world world observations ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  refine ⟨SectorLisp.X86.runtime_apply_resource_budget_semantics source,?_⟩
  obtain ⟨first,rest,other,cell,second,sameState,noObservations,sourceSize⟩ := runtime_apply_cdr_source_fields source kind
  subst output
  subst observations
  have bound := runtime_apply_cdr_symbol_bound kind
  have low : symbol≤50 := by omega
  have notAtom : symbol≠50 := by omega
  obtain ⟨target,count⟩ := fullImage_builtin_selection_kind low notAtom
  rw [kind] at target count
  simp only [fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] at target count
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,ip1,firstWord,firstBound,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_builtin_selection_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data cell
      operatorWord low notAtom argumentWord entry platform quiet
  rw [target] at ip1
  rw [count] at cpu1 core1 bios1
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [frame1.registers .sp (by decide)];exact upper
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,resultBound,returned2,stack2,common2,data2,words2,quiet2⟩ :=
    fullCompile_cdr_return_bios_events world profiles haltProfile waitProfile compiled common1 data1 ip1 second firstWord upper1
      platform {quiet1 with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 17 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  refine ⟨.cdr kind cell second,sourceSize,first,rest,other,final,_,cell,second,RunControl.steps_trans run1 run2,cpu,
    fullImageGcArchitectureCore_steps_trans core1 core2,SectorLisp.X86.bios_execution_base_steps cpu world,result2,resultBound,?_,?_,
    common2,data2,(fun offset => (words2 offset).trans (words1 offset)),?_⟩
  · rw [returned2,frame1.registers .sp (by decide)];exact words1 _
  · rw [stack2,frame1.registers .sp (by decide)]
  · exact {quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}
end SlispCompiler.Correctness
