import SlispCompiler.Correctness.FullImageNativeCallParse
import SlispCompiler.Correctness.FullImageNativeApplicationCallCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual near-CALL parse, ordered RAM stack write epochs and retirement.
Aided by Muse Spark and Codex. -/
def fullImageNativeCallData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageNativeCallConsumed queued before.bus.machine site}
    before.bus.machine.arch.memory []

def fullImageNativeCallWritten (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageNativeCallData queued site before).bus
    (fullImageGcCallWorld before.bus.machine.arch),fullImageGcCallWorld before.bus.machine.arch⟩

def fullImageNativeCallRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (displacement : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNearCallDecoded displacement).instruction before.bus.machine
    (fullImageNativeCallWritten queued site before) (fullImageRamNearCallArch displacement before.bus.machine.arch)

def fullImageNativeCallReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (displacement : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeCallRetired queued profiles site displacement before) before.inputs

theorem fullImage_native_call_data_arch (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeCallData queued site before).bus.machine.arch=before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCallData,fullImageNativeCallConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

/-- No successful parse/write history or expected stack word is an input. -/
theorem fullImage_native_call_event_step (queued : Bool) {site : Nat} {displacement : Word}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeCallBytes before.bus.machine site displacement)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : before.bus.machine.busOwner=.cpu)
    (platform : environment.platform=OperandBus.ramPlatform) (coherent : before.world=before.bus.machine.arch.memory)
    (running : before.bus.machine.mode=.running) (noReset : before.inputs.reset=false)
    (previousReset : before.previousReset=false) (boundary : before.phase=.boundary)
    (idle : before.bus.cycleActive=false) (noAcknowledge : before.bus.acknowledge=none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr=.executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeCallEvents queued before.bus.machine site)
        (fullImageGcReadEpochEvents (fullImageGcCallBeats before.bus.machine.arch))
        (fullImageGcCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageNativeCallReturned queued profiles site displacement before)) := by
  let parsed := fullImageNativeCallParsed queued before.bus.machine site displacement bytes fixed bound queue next oddQueued owner
  have dataGrant : BusControl.grantDecision (fullImageNativeCallData queued site before).bus before.inputs.hold=none := by
    cases queued <;> by_cases even : site%2=0
    all_goals simpa [fullImageNativeCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageNativeCallConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,even,BusControl.grantDecision] using noGrant
  have dataOwner : (fullImageNativeCallData queued site before).bus.machine.busOwner=.cpu := by
    cases queued <;> by_cases even : site%2=0
    all_goals simpa [fullImageNativeCallData,fullImageNativeCallConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,even,ExecutionPhases.begin,ExecutionData.beginInstruction] using owner
  have history := fullImageRam_write_epoch (before:=fullImageNativeCallData queued site before) (inputs:=before.inputs)
    (fullImageGcCallAddress before.bus.machine.arch) (before.bus.machine.arch.ip+3) rfl noReset dataOwner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (fullImageGcCallBeats before.bus.machine.arch))
      (fullImageGcCallBeats before.bus.machine.arch) (fullImageNativeCallRetired queued profiles site displacement before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle noAcknowledge none _
      (fullImageNativeCallWritten queued site before) (fullImageRamNearCallArch displacement before.bus.machine.arch) rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 3 (.callNear (.relative displacement))
          (fullImageNativeCallData queued site before).bus.machine.arch _ _ _ _
        rw [fullImage_native_call_data_arch]
        exact fullImageRam_nearCall_action profiles displacement before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩;rw [running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageNativeCallRetired queued profiles site displacement before) before.inputs canOperate boundary running decision epoch)

/-- CALL retirement flushes speculative prefetch and retains the actual
CPU/data result; the caller return word will follow from that same state. -/
theorem fullImage_native_call_returned_frame (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (displacement : Word)
    (before : InputControl.State Memory) :
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch=fullImageRamNearCallArch displacement before.bus.machine.arch ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.prefetch.bytes=[] ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+3+displacement ∧
    (fullImageNativeCallReturned queued profiles site displacement before).world=fullImageGcCallWorld before.bus.machine.arch ∧
    (fullImageNativeCallReturned queued profiles site displacement before).inputs=before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCallReturned,fullImageNativeCallRetired,fullImageNativeCallWritten,
    fullImageNativeCallData,fullImageNativeCallConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end SlispCompiler.Correctness
