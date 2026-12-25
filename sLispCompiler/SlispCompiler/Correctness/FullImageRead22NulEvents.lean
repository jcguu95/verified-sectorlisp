import SlispCompiler.Correctness.FullImageRead22NulParse
import SlispCompiler.Correctness.FullImageGcRamEpoch
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Real MOV [DI],BH byte RAM epoch and retirement, fresh or queued.
aided by Muse Spark and Codex. -/
def fullImageRead22NulData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageRead22NulConsumed queued before.bus.machine site} before.bus.machine.arch.memory []
def fullImageRead22NulWritten (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageRead22NulData queued site before).bus
    (fullImageRead22NulWorld before.bus.machine.arch),fullImageRead22NulWorld before.bus.machine.arch⟩
def fullImageRead22NulRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageRead22NulDecoded.instruction before.bus.machine
    (fullImageRead22NulWritten queued site before) (fullImageRead22NulArch before.bus.machine.arch)
def fullImageRead22NulReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead22NulRetired queued profiles site before) before.inputs

theorem fullImage_read22_nul_event_step (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageRead22NulBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x88] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead22NulEvents queued before.bus.machine site)
        (fullImageGcReadEpochEvents (fullImageRead22NulBeats before.bus.machine.arch))
        (fullImageRead22NulBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageRead22NulReturned queued profiles site before)) := by
  let parsed := fullImageRead22NulParsed queued before.bus.machine site bytes fixed bound queue next oddQueued ready.owner
  have grant : BusControl.grantDecision (fullImageRead22NulData queued site before).bus before.inputs.hold=none := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageRead22NulData,fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte]
    all_goals simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,BusControl.grantDecision] using ready.noGrant
  have dataOwner : (fullImageRead22NulData queued site before).bus.machine.busOwner=.cpu := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageRead22NulData,fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte]
    all_goals exact ready.owner
  have response : BusAccess.RamStep (fullImageRead22NulData queued site before).world
      (.writeByte (.memory (fullImageRead22NulAddress before.bus.machine.arch)) (SectorLisp.X86.readByteReg before.bus.machine.arch .bh))
      (fullImageRead22NulWorld before.bus.machine.arch) := BusAccess.RamStep.writeByte _ _ _
  have history := fullImageGcRam_epoch_one (before:=fullImageRead22NulData queued site before) (inputs:=before.inputs)
    rfl ready.noReset dataOwner ready.idle grant response
  have dataArch : (fullImageRead22NulData queued site before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageRead22NulData,fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageRead22NulBeats before.bus.machine.arch)) (fullImageRead22NulBeats before.bus.machine.arch)
      (fullImageRead22NulRetired queued profiles site before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed ready.idle ready.acknowledge none _
      (fullImageRead22NulWritten queued site before) (fullImageRead22NulArch before.bus.machine.arch) rfl history
      (by change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageRead22NulDecoded.instruction
            (fullImageRead22NulData queued site before).bus.machine.arch _ _ _ _
          rw [dataArch];exact fullImage_read22_nul_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨ready.noReset,ready.previousReset,by rw [ready.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageRead22NulRetired queued profiles site before) before.inputs operate ready.boundary ready.running ready.decision epoch)

theorem fullImage_read22_nul_returned_frame (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead22NulReturned queued profiles site before).bus.machine.arch=fullImageRead22NulArch before.bus.machine.arch ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.prefetch=(fullImageRead22NulConsumed queued before.bus.machine site).prefetch ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageRead22NulReturned queued profiles site before).world=(fullImageRead22NulReturned queued profiles site before).bus.machine.arch.memory ∧
    (fullImageRead22NulReturned queued profiles site before).inputs=before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead22NulReturned,fullImageRead22NulRetired,fullImageRead22NulWritten,fullImageRead22NulData,
    fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_event_step
