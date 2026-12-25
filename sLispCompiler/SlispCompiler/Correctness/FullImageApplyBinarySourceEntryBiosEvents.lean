import SlispCompiler.Correctness.FullImageBinaryArgumentsBiosEvents
import SlispCompiler.Correctness.FullImageBinarySelectionBiosEvents
import SlispCompiler.Correctness.FullImageApplyBuiltinSourceSelectionBiosEvents

/- All genuine source CONS/EQ tags reach actual primitive entry with both arguments.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem runtime_apply_binary_symbol_bounds {symbol : Nat}
    (kind : AssemblyLisp.builtinKind symbol=.cons ∨ AssemblyLisp.builtinKind symbol=.eq) :
    42≤symbol ∧ symbol<50 := by
  unfold AssemblyLisp.builtinKind at kind
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals simp_all
  all_goals omega

theorem runtime_apply_binary_source_fields
    {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.cons ∨ AssemblyLisp.builtinKind symbol=.eq) :
    ∃ first tail second rest, AssemblyLisp.fetch semantic.eval arguments=some (first,tail) ∧
      AssemblyLisp.fetch semantic.eval tail=some (second,rest) ∧ observations=[] ∧ sourceReserve=16 := by
  cases source with
  | eq selected cell second => exact ⟨_,_,_,_,cell,second,rfl,rfl⟩
  | cons selected cell second capacity => exact ⟨_,_,_,_,cell,second,rfl,rfl⟩
  | resolve selected lookup child => simp_all
  | atom selected cell => simp_all
  | car selected cell second => simp_all
  | cdr selected cell second => simp_all
  | read selected cell fit bounds => simp_all
  | print selected cell fit => simp_all

/-- This seventeen-step prefix reaches CONS240 or queued EQ281 before executing
its primitive effect. The full source output/result indices are preserved, and
resources are proved for the actual current input state at this entry. -/
theorem fullCompile_apply_binary_source_entry_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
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
    (kind : AssemblyLisp.builtinKind symbol=.cons ∨ AssemblyLisp.builtinKind symbol=.eq)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    sourceReserve=16 ∧ observations=[] ∧
    ∃ first tail second rest final events,
      AssemblyLisp.fetch semantic.eval arguments=some (first,tail) ∧ AssemblyLisp.fetch semantic.eval tail=some (second,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 17 before.bus.machine.arch final.bus.machine.arch world world observations ∧
      final.bus.machine.arch.ip=(if symbol=42 then 240 else 281) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr second ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail+2 ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next second ∧
      final.bus.machine.arch.flags.zero=decide (symbol=42) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if symbol=42 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=(if symbol=42 then 240 else 282) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨lower,upper⟩ := runtime_apply_binary_symbol_bounds kind
  obtain ⟨first,tail,second,rest,cell,secondCell,noObservations,sourceSize⟩ := runtime_apply_binary_source_fields source kind
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,ip1,zero1,firstWord,firstBound,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_binary_selection_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data cell
      operatorWord lower upper argumentWord entry platform quiet
  have arguments1 := (frame1.registers .si (by decide)).trans argumentWord
  obtain ⟨final,events2,run2,cpu2,core2,bios2,ip2,di2,ax2,si2,boundFirst,boundSecond,flags2,memory2,segments2,regs2,common2,data2,words2,queue2,cursor2,ready2⟩ :=
    fullCompile_binary_arguments_bios_events world profiles haltProfile waitProfile compiled common1 data1 cell secondCell
      arguments1 firstWord ip1 platform {quiet1 with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 17 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  have zero2 : final.bus.machine.arch.flags.zero=decide (symbol=42) := by rw [flags2];exact zero1
  rw [zero1] at ip2 queue2 cursor2
  refine ⟨SectorLisp.X86.runtime_apply_resource_budget_semantics source,sourceSize,noObservations,first,tail,second,rest,final,_,
    cell,secondCell,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,?_,?_,di2,ax2,si2,
    boundFirst,boundSecond,zero2,(regs2 .sp (by decide) (by decide)).trans (frame1.registers .sp (by decide)),common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_,?_,quiet1.toNativeReady.trans ready2⟩
  · rw [noObservations];exact SectorLisp.X86.bios_execution_base_steps cpu world
  · simpa only [decide_eq_true_eq] using ip2
  · simpa only [decide_eq_true_eq] using queue2
  · simpa only [decide_eq_true_eq] using cursor2
end SlispCompiler.Correctness
