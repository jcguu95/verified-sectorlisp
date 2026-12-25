import SlispCompiler.Correctness.FullImageInternScasParse
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- SCASB performs a real RAM read epoch before retirement.
Aided by Muse Spark and Codex. -/
def fullImageInternScasInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.base .scasb)
def fullImageInternScasData (queued : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageInternScasConsumed queued before.bus.machine} before.bus.machine.arch.memory []
def fullImageInternScasRetired (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles fullImageInternScasDecoded.instruction before.bus.machine
    (fullImageInternScasData queued before) (fullImageInternScasArch before.bus.machine.arch)
def fullImageInternScasReturned (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageInternScasRetired queued profiles before) before.inputs

theorem fullImage_intern_scas_event_step (queued : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xae] else [])
    (opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xae)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternScasEvents queued before.bus.machine)
        (fullImageGcReadEpochEvents [fullImageInternScasBeat before.bus.machine.arch])
        [fullImageInternScasBeat before.bus.machine.arch] before.inputs))
      (.ordinary (fullImageInternScasReturned queued profiles before)) := by
  let parsed := fullImageInternScasParsed queued before.bus.machine queue opcode ready.owner
  have dataArch : (fullImageInternScasData queued before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> simp only [fullImageInternScasData,fullImageInternScasConsumed,Bool.false_eq_true,ite_true,ite_false] <;> rfl
  have grant : BusControl.grantDecision (fullImageInternScasData queued before).bus before.inputs.hold=none := by
    cases queued
    all_goals simpa [fullImageInternScasData,fullImageInternScasConsumed,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,Prefetch.consume,fullImageRetFreshConsumed,BusControl.grantDecision] using ready.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageInternScasData queued before) before.inputs
      (fullImageGcReadEpochEvents [fullImageInternScasBeat before.bus.machine.arch])
      [fullImageInternScasBeat before.bus.machine.arch] (fullImageInternScasData queued before) before.inputs := by
    apply fullImageGcReadBeat_epoch rfl ready.noReset
    · cases queued
      all_goals simpa [fullImageInternScasData,fullImageInternScasConsumed,ExecutionPhases.begin,ExecutionData.beginInstruction,
        Prefetch.consume,fullImageRetFreshConsumed] using ready.owner
    · exact ready.idle
    · exact grant
    · exact dataArch.symm ▸ rfl
    · exact BusAccess.RamStep.readByte _ _
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents [fullImageInternScasBeat before.bus.machine.arch])
      [fullImageInternScasBeat before.bus.machine.arch] (fullImageInternScasRetired queued profiles before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed ready.idle ready.acknowledge
      none _ (fullImageInternScasData queued before) (fullImageInternScasArch before.bus.machine.arch) rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternScasDecoded.instruction
          (fullImageInternScasData queued before).bus.machine.arch _ _ _ _
        rw [dataArch];exact fullImage_intern_scas_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨ready.noReset,ready.previousReset,by rw [ready.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageInternScasRetired queued profiles before)
    before.inputs operate ready.boundary ready.running ready.decision epoch)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_scas_event_step
