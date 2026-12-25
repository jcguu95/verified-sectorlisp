import SlispCompiler.Correctness.FullImageNativeJumpParse
import SlispCompiler.Correctness.FullImageGcPatchEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeJumpData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeJumpConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageNativeJumpRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (displacement : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNearJumpDecoded displacement).instruction before.bus.machine
    (fullImageNativeJumpData queued site before)
    (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+3+displacement))

def fullImageNativeJumpReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (displacement : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeJumpRetired queued profiles site displacement before) before.inputs

/-- Retirement erases the consumed queue after the actual read history. This
identity transports the already proved arbitrary-word jump frame, not its parse. -/
theorem fullImage_native_jump_returned_eq (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (displacement : Word)
    (before : InputControl.State Memory) :
    fullImageNativeJumpReturned queued profiles site displacement before = fullImageNearJumpReturned profiles displacement before := by
  cases queued <;> by_cases even : site % 2 = 0
  all_goals simp only [fullImageNativeJumpReturned,fullImageNativeJumpRetired,fullImageNativeJumpData,
    fullImageNativeJumpConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_native_jump_event_step (queued : Bool) {site : Nat} {displacement : Word}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeJumpBytes before.bus.machine site displacement)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeJumpEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeJumpReturned queued profiles site displacement before)) := by
  let parsed := fullImageNativeJumpParsed queued before.bus.machine site displacement bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeJumpData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeJumpData,fullImageNativeJumpConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeJumpRetired queued profiles site displacement before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeJumpData queued site before)
      (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+3+displacement)) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 3 (.jumpNear (.relative displacement))
          (fullImageNativeJumpData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact ExecutionData.Action.jump _ _ _ _ _ _ (JumpBus.Action.nearRelative before.bus.machine.arch before.bus.machine.arch.memory displacement))
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeJumpRetired queued profiles site displacement before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_native_jump_returned_core {image : Image} (queued : Bool) (profiles : ExecutionData.Profiles)
    (site target : Nat) (before : InputControl.State Memory)
    (loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site target)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageNativeJumpReturned queued profiles site (BitVec.ofNat 16 (target+65536-(site+3))) before).bus.machine.arch := by
  rw [fullImage_native_jump_returned_eq]
  exact nativeGc_relativeJump_step loaded cs entry

theorem fullImage_native_jump_returned_ip (queued : Bool) (profiles : ExecutionData.Profiles)
    (site target : Nat) (before : InputControl.State Memory) (bound : site+3 ≤ 65536)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 site) :
    (fullImageNativeJumpReturned queued profiles site (BitVec.ofNat 16 (target+65536-(site+3))) before).bus.machine.arch.ip = BitVec.ofNat 16 target := by
  rw [fullImage_native_jump_returned_eq]
  exact resolvedRuntimePatch_execute_ip before.bus.machine.arch site target bound entry

theorem fullImageNearJump_returned_decision (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNearJumpReturned profiles displacement before).bus.machine.arch.flags
      (fullImageNearJumpReturned profiles displacement before).bus.machine.pending
      (fullImageNearJumpReturned profiles displacement before).bus.machine.recognition
      (fullImageNearJumpReturned profiles displacement before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageNearJumpReturned,InputControl.afterInstruction,ExecutionPhases.retire,fullImageGcPatchData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTripleConsumed,fullImageNearJumpDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.setIp,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageNearJump_returned_noGrant (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNearJumpReturned profiles displacement before).bus
      (fullImageNearJumpReturned profiles displacement before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageNearJumpReturned,InputControl.afterInstruction,ExecutionPhases.retire,
    fullImageNearJumpDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.reinitialize,
    fullImageGcPatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTripleConsumed,unlocked] using noGrant

end SlispCompiler.Correctness
