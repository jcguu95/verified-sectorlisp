import SlispCompiler.Correctness.FullImageApplyBuiltinHeaderTotalBiosEvents
import SectorLisp.X86.RuntimeResourceBudget

/- Source Apply resource constructors supply precisely the real low-builtin first-argument read.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem runtime_apply_symbolic_low_fetch
    {policy : AssemblyConcrete.StackPolicy} {limit symbol sourceReserve : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve) (low : symbol≤50) :
    ∃ first rest, AssemblyLisp.fetch semantic.eval arguments=some (first,rest) := by
  cases source with
  | resolve kind lookup child =>
    have above := (AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind
    omega
  | eq kind cell second => exact ⟨_,_,cell⟩
  | cons kind cell second capacity => exact ⟨_,_,cell⟩
  | atom kind cell => exact ⟨_,_,cell⟩
  | car kind cell second => exact ⟨_,_,cell⟩
  | cdr kind cell second => exact ⟨_,_,cell⟩
  | read kind cell fit bounds => exact ⟨_,_,cell⟩
  | print kind cell fit => exact ⟨_,_,cell⟩

theorem fullCompile_apply_symbolic_source_header_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {localEnvironment arguments result : Ptr}
    {policy : AssemblyConcrete.StackPolicy} {output : AssemblyConcrete.RuntimeEvalState}
    {observations : List SectorLisp.X86.BiosEvent}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol<32768) (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest final events,
      (symbol≤50 → AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (if 50<symbol then 4 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if 50<symbol then 4 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if 50<symbol then 4 else 6) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=(if 50<symbol then SectorLisp.X86.builtinHeader2 (SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch)
        else SectorLisp.X86.builtinHeader4 (SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch)) ∧
      final.bus.machine.arch.ip=(if 50<symbol then 329 else if symbol=50 then 367 else 260) ∧
      final.bus.machine.arch.regs .di=(if 50<symbol then before.bus.machine.arch.regs .di else SectorLisp.X86.encodePtr first) ∧
      (symbol≤50 → SectorLisp.X86.PtrInHeap semantic.eval.data.next first) ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have fields : ∃ first rest, symbol≤50 → AssemblyLisp.fetch semantic.eval arguments=some (first,rest) := by
    by_cases low : symbol≤50
    · obtain ⟨first,rest,cell⟩ := runtime_apply_symbolic_low_fetch source low
      exact ⟨first,rest,fun _ => cell⟩
    · exact ⟨.atom 0,.atom 0,fun impossible => False.elim (low impossible)⟩
  obtain ⟨first,rest,lowCell⟩ := fields
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩ :=
    fullCompile_apply_builtin_header_total_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data
      lowCell functionWord bounded argumentWord entry platform quiet
  exact ⟨first,rest,final,events,lowCell,run,cpu,core,bios,arch,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩
end SlispCompiler.Correctness
