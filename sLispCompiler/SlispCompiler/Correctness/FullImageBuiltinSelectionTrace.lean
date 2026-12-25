import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImageBuiltinSymbolDecision

/- Composable actual compare/branch traces, retaining exact source resources.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

structure FullImageBuiltinSelectionTrace (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (limit reserve : Nat) (localEnvironment : Ptr) (world : SectorLisp.X86.BiosWorld)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before final : InputControl.State Memory) (steps : Nat) (events : List RunControl.Event) : Prop where
  run : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final)
  cpu : SectorLisp.X86.RuntimeCore.Steps steps before.bus.machine.arch final.bus.machine.arch
  core : SectorLisp.X86.ArchitectureCore.Steps steps before.bus.machine.arch final.bus.machine.arch
  bios : SectorLisp.X86.BiosExecution steps before.bus.machine.arch final.bus.machine.arch world world []
  common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment
  data : DataBytesLoaded image final.bus.machine.arch
  frame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch
  words : ∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset
  quiet : FullImageGcRecursiveEventQuiet before final

variable {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
  {localEnvironment : Ptr} {world : SectorLisp.X86.BiosWorld} {environment : InterruptLifecycle.Environment Memory}
  {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}

theorem FullImageBuiltinSelectionTrace.trans {before middle final : InputControl.State Memory} {n m : Nat}
    {events1 events2 : List RunControl.Event}
    (first : FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile before middle n events1)
    (second : FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile middle final m events2) :
    FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile before final (n+m) (events1++events2) := by
  have cpu := fullImageConsCpu_steps_trans first.cpu second.cpu
  exact ⟨RunControl.steps_trans first.run second.run,cpu,fullImageGcArchitectureCore_steps_trans first.core second.core,
    SectorLisp.X86.bios_execution_base_steps cpu world,second.common,second.data,
    ⟨second.frame.memory.trans first.frame.memory,second.frame.segments.trans first.frame.segments,
      second.frame.registers.trans first.frame.registers,second.frame.direction.trans first.frame.direction,
      second.frame.interrupt.trans first.frame.interrupt,second.frame.trap.trans first.frame.trap⟩,
    fun offset => (second.words offset).trans (first.words offset),
    {second.quiet with inputs:=second.quiet.inputs.trans first.quiet.inputs}⟩

theorem fullCompile_builtin_symbol_pair_trace (row : FullImageBuiltinCompareSite)
    {text : String} {symbol : Nat} {before : InputControl.State Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol)) (bound : symbol≤50)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 row.site)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events, FullImageBuiltinSelectionTrace image semantic limit reserve localEnvironment world environment profiles haltProfile waitProfile before final 2 events ∧
      final.bus.machine.arch.ip=(if row.symbolTest symbol then row.target else BitVec.ofNat 16 (row.site+4)) := by
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,common,dataFinal,words,quietFinal⟩ :=
    fullCompile_builtin_compare_source_bios_events row world profiles haltProfile waitProfile compiled pre data entry platform quiet
  rw [fullImage_builtin_symbol_test row word bound] at ip
  have frame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact fullImage_builtin_compare_arch_frame row before.bus.machine.arch
  exact ⟨final,events,⟨run,cpu,core,bios,common,dataFinal,frame,words,quietFinal⟩,ip⟩
end SlispCompiler.Correctness
