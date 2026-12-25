import SlispCompiler.Correctness.FullImagePrintRouteLoaded
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents

/- Actual compiler-resolved PRINT routing near jumps, with current resources.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

inductive PrintRouteJumpSlot where | skip | cell | atom deriving DecidableEq

def PrintRouteJumpSlot.offset : PrintRouteJumpSlot → Nat | .skip => 16 | .cell => 19 | .atom => 22

def PrintRouteJumpSlot.destination : PrintRouteJumpSlot → Nat → Nat
  | .skip,target => target+22 | .cell,_ => 122 | .atom,_ => 174

theorem fullCompile_print_route_jump_bios_events (slot : PrintRouteJumpSlot) (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels 10=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+slot.offset))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+slot.offset+(if queued then 1 else 0)))
    (oddQueued : queued=true → (target+slot.offset)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (slot.destination target) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨bound,skip,cell,atom⟩ := fullCompile_print_route_jumps_loaded compiled pre.nativeCode found
  have loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch (target+slot.offset) (slot.destination target) := by
    cases slot <;> assumption
  have jumpBound : target+slot.offset+3≤65536 := by cases slot <;> simp_all [PrintRouteJumpSlot.offset] <;> omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,core,arch,common,loadedData,words,quiet⟩ :=
    fullImage_native_jump_resources queued profiles haltProfile waitProfile pre data loaded pre.codeSegment fixed jumpBound entry
      queue next oddQueued platform ready
  have cpu := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu loaded pre.codeSegment jumpBound entry) core
  exact ⟨final,events,run,cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,by rw [arch];rfl,
    by rw [arch];rfl,by rw [arch];rfl,by rw [arch];rfl,by rw [arch];rfl,common,loadedData,words,quiet⟩

end SlispCompiler.Correctness
