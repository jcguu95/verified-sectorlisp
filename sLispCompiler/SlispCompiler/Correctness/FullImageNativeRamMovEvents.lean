import SlispCompiler.Correctness.FullImageNativeRamMovAction
import SlispCompiler.Correctness.FullImageNativeEventReady

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeRamMovData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageNativeFourConsumed queued before.bus.machine site} before.bus.machine.arch.memory []
def fullImageNativeRamMovRetired (kind : FullImageNativeRamMovKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNativeRamMovDecoded kind).instruction before.bus.machine
    (fullImageNativeRamMovData queued site before) (fullImageNativeRamMovArch kind before.bus.machine.arch)
def fullImageNativeRamMovReturned (kind : FullImageNativeRamMovKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeRamMovRetired kind queued profiles site before) before.inputs

theorem fullImage_native_ram_mov_returned_arch (kind : FullImageNativeRamMovKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch=fullImageNativeRamMovArch kind before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImageNativeRamMovDecoded kind).instruction before.bus.machine
    {(fullImageNativeRamMovData queued site before).bus.machine with arch := fullImageNativeRamMovArch kind before.bus.machine.arch} .completed profiles.trapSampling

/-- Actual four-byte instruction fetch, original-address RAM read epoch,
register transfer and retirement construct one legal instruction event. -/
theorem fullImage_native_ram_mov_event_step (kind : FullImageNativeRamMovKind) (queued : Bool)
    {site : Nat} {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeRamMovBytes kind before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+4≤65536) (queue : before.bus.machine.prefetch.bytes=if queued then [0x8b] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeFourEvents queued before.bus.machine site 0x8b)
        (fullImageGcReadEpochEvents (fullImageNativeRamMovBeats kind before.bus.machine.arch))
        (fullImageNativeRamMovBeats kind before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageNativeRamMovReturned kind queued profiles site before)) := by
  let parsed := fullImageNativeRamMovParsed kind queued before.bus.machine site bytes fixed bound queue next oddQueued ready.owner
  have dataArch : (fullImageNativeRamMovData queued site before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have grant : BusControl.grantDecision (fullImageNativeRamMovData queued site before).bus before.inputs.hold=none := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false]
    all_goals simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,BusControl.grantDecision,ready.unlocked] using ready.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageNativeRamMovData queued site before) before.inputs
      (fullImageGcReadEpochEvents (fullImageNativeRamMovBeats kind before.bus.machine.arch))
      (fullImageNativeRamMovBeats kind before.bus.machine.arch) (fullImageNativeRamMovData queued site before) before.inputs := by
    have result := fullImageRam_read_epoch (before := fullImageNativeRamMovData queued site before)
      (fullImageNativeRamMovAddress kind before.bus.machine.arch) rfl ready.noReset
      (by cases queued <;> by_cases even : site%2=0
          all_goals simp only [fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ready.owner)
      ready.idle grant (by rw [dataArch];rfl)
    simpa only [fullImageNativeRamMovBeats,dataArch] using result
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageNativeRamMovBeats kind before.bus.machine.arch))
      (fullImageNativeRamMovBeats kind before.bus.machine.arch) (fullImageNativeRamMovRetired kind queued profiles site before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed ready.idle ready.acknowledge
      none (fullImageNativeRamMovBeats kind before.bus.machine.arch) (fullImageNativeRamMovData queued site before)
      (fullImageNativeRamMovArch kind before.bus.machine.arch) rfl history
      (by change ExecutionData.Action OperandBus.ramPlatform profiles none 4 (fullImageNativeRamMovDecoded kind).instruction
            (fullImageNativeRamMovData queued site before).bus.machine.arch before.bus.machine.arch.memory
            (fullImageNativeRamMovBeats kind before.bus.machine.arch) (fullImageNativeRamMovArch kind before.bus.machine.arch) before.bus.machine.arch.memory
          rw [dataArch];exact fullImage_native_ram_mov_action kind profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨ready.noReset,ready.previousReset,?_⟩;rw [ready.running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageNativeRamMovRetired kind queued profiles site before) before.inputs operate ready.boundary ready.running ready.decision epoch)

end SlispCompiler.Correctness
