import SlispCompiler.Correctness.FullImagePrintDispatchBiosEvents
import SlispCompiler.Correctness.FullImageApplyBuiltinSourceSelectionBiosEvents

/- Genuine source PRINT fitting survives the actual full-image argument dispatch.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem runtime_apply_print_symbol {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.print) : symbol=28 := by
  unfold AssemblyLisp.builtinKind at kind
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals try (split at kind)
  all_goals simp_all

theorem runtime_apply_print_source_fields
    {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.print) :
    ∃ first rest, AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      AssemblyConcrete.PrintStackFits policy ⟨0,2⟩ semantic arguments first localEnvironment output result observations ∧
      sourceReserve=max 16 (policy.printReserve semantic arguments) := by
  cases source with
  | print selected cell fits => exact ⟨_,_,cell,fits,rfl⟩
  | resolve selected lookup child => simp_all
  | atom selected cell => simp_all
  | car selected cell second => simp_all
  | cdr selected cell second => simp_all
  | eq selected cell second => simp_all
  | cons selected cell second capacity => simp_all
  | read selected cell fit bounds => simp_all

theorem fullCompile_apply_print_source_entry_bios_events
    (world : SectorLisp.X86.BiosWorld) (dispatchAuxiliary markerAuxiliary : Bool) (profiles : ExecutionData.Profiles)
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
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (argumentsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next arguments)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    sourceReserve=max 16 (policy.printReserve semantic arguments) ∧
    ∃ first rest final events,
      AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      AssemblyConcrete.PrintStackFits policy ⟨0,2⟩ semantic arguments first localEnvironment output result observations ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 11 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 11 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if arguments=.atom 0 then 165 else 170) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr first ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=(if arguments=.atom 0 then [0xb0] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if arguments=.atom 0 then 166 else 170) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  have symbolEq := runtime_apply_print_symbol kind
  obtain ⟨first,rest,cell,fits,sourceSize⟩ := runtime_apply_print_source_fields source kind
  obtain ⟨actualFirst,actualRest,middle,events1,actualCell,run1,cpu1,core1,bios1,ip1,di1,bound1,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_builtin_source_selection_bios_events dispatchAuxiliary world profiles haltProfile waitProfile compiled pre data source
      operatorWord (by omega) (by omega) argumentWord entry platform quiet
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (actualCell.symm.trans cell))
  have ip : middle.bus.machine.arch.ip=159 := by simpa only [kind,fullImageBuiltinKindEntry] using ip1
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,ip2,si2,di2,regs2,common2,data2,queue2,cursor2,words2,ready2⟩ :=
    fullCompile_print_dispatch_bios_events world markerAuxiliary profiles haltProfile waitProfile compiled common1 data1 ip
      platform {quiet1 with inputs:=rfl}
  have arguments1 : middle.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments :=
    (frame1.registers .si (by decide)).trans argumentWord
  have zero : SectorLisp.X86.encodePtr arguments=0 ↔ arguments=.atom 0 := by
    constructor
    · intro encoded
      exact SectorLisp.X86.encodePtr_injective pre.representation.runtime.evaluation.heap.capacity argumentsBound
        (by change (0 : Nat)<32768;decide) encoded
    · intro same;rw [same];rfl
  have cpuPrefix : SectorLisp.X86.RuntimeCore.Steps 8 before.bus.machine.arch middle.bus.machine.arch := by
    simpa only [kind,fullImageBuiltinKindPrefixCount] using cpu1
  have cpu : SectorLisp.X86.RuntimeCore.Steps 11 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpuPrefix cpu2
  exact ⟨SectorLisp.X86.runtime_apply_resource_budget_semantics source,sourceSize,actualFirst,actualRest,final,_,cell,fits,
    RunControl.steps_trans run1 run2,cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,
    by simpa only [arguments1,zero] using ip2,si2.trans di1,di2.trans arguments1,bound1,
    (regs2 .sp (by decide) (by decide)).trans (frame1.registers .sp (by decide)),common2,data2,
    by simpa only [arguments1,zero] using queue2,by simpa only [arguments1,zero] using cursor2,
    fun offset => (words2 offset).trans (words1 offset),quiet1.toNativeReady.trans ready2⟩
end SlispCompiler.Correctness
