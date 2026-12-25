import SlispCompiler.Correctness.FullImageXchgDxAction
import SlispCompiler.Correctness.FullImageFreshByteRead
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual queued/fresh opcode92, both original register values read before writes.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageXchgDxConsumed (queued : Bool) (machine : Machine) :=
  if queued then Prefetch.consume machine [] .firstByte else fullImageFreshByteConsumed true machine

def fullImageXchgDxFetchEvents (queued : Bool) (machine : Machine) : List PrefetchBus.Event :=
  if queued then [.consumed true 0x92] else fullImageFreshByteEvents true machine 0x92

def fullImageXchgDxData (queued : Bool) (before : InputControl.State Memory) :=
  ExecutionPhases.begin {before.bus with machine:=fullImageXchgDxConsumed queued before.bus.machine} before.bus.machine.arch.memory []
def fullImageXchgDxRetired (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles fullImageXchgDxDecoded.instruction before.bus.machine (fullImageXchgDxData queued before)
    (fullImageXchgDxArch before.bus.machine.arch)
def fullImageXchgDxReturned (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageXchgDxRetired queued profiles before) before.inputs

theorem fullImage_xchg_dx_event_step (queued : Bool)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x92] else [])
    (actual : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x92)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageXchgDxFetchEvents queued before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImageXchgDxReturned queued profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageXchgDxConsumed queued before.bus.machine) before.bus.machine.arch.memory before.bus.machine.arch.memory :=
    {events:=fullImageXchgDxFetchEvents queued before.bus.machine,bytes:=[0x92],decoded:=fullImageXchgDxDecoded,actualParse:=rfl,exhausted:=rfl,read:=by
      cases queued
      · exact fullImage_fresh_byte_read true before.bus.machine 0x92 queue (actual rfl) ready.owner
      · exact PrefetchBus.ReadBytes.consume true before.bus.machine _ _ _ 0x92 [] [] [] queue (PrefetchBus.ReadBytes.done false _ _)}
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageXchgDxRetired queued profiles before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed ready.idle ready.acknowledge
      none [] (fullImageXchgDxData queued before) (fullImageXchgDxArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ ready.noReset) (by
        have same : (fullImageXchgDxData queued before).bus.machine.arch=before.bus.machine.arch := by cases queued <;> rfl
        change ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageXchgDxDecoded.instruction
          (fullImageXchgDxData queued before).bus.machine.arch _ _ _ _
        rw [same];exact fullImage_xchg_dx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := ⟨ready.noReset,ready.previousReset,by rw [ready.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] [] (fullImageXchgDxRetired queued profiles before)
    before.inputs canOperate ready.boundary ready.running ready.decision epoch)

theorem fullImage_xchg_dx_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageXchgDxReturned queued profiles before).bus.machine.arch=fullImageXchgDxArch before.bus.machine.arch := by cases queued <;> rfl

theorem fullImage_xchg_dx_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (actual : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x92) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageXchgDxReturned queued profiles before).bus.machine.arch := by
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=146::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=146::_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,actual];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.xchgReg .ax .dx)))),1) := by rw [fetched];rfl
  rw [fullImage_xchg_dx_returned_arch]
  exact ⟨_,_,decoded,.base false (.base (.base (.core (.xchgReg .ax .dx)))) 1 before.bus.machine.arch⟩

theorem fullImage_xchg_dx_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (ready : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageXchgDxReturned queued profiles before) := by
  have noGrant : BusControl.grantDecision (fullImageXchgDxReturned queued profiles before).bus before.inputs.hold=none := by
    cases queued <;> simpa [BusControl.grantDecision,fullImageXchgDxReturned,InputControl.afterInstruction,fullImageXchgDxRetired,
      ExecutionPhases.retire,fullImageXchgDxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageXchgDxConsumed,
      fullImageFreshByteConsumed,Prefetch.consume,fullImageXchgDxDecoded,Retirement.finishData,Retirement.needsQueueReset,ready.unlocked] using ready.noGrant
  have decision : InterruptControl.chooseBoundary (fullImageXchgDxReturned queued profiles before).bus.machine.arch.flags
      (fullImageXchgDxReturned queued profiles before).bus.machine.pending (fullImageXchgDxReturned queued profiles before).bus.machine.recognition
      before.inputs.intr=.executeNext := by
    cases queued <;> cases sampling : profiles.trapSampling <;>
      simp [fullImageXchgDxReturned,InputControl.afterInstruction,fullImageXchgDxRetired,ExecutionPhases.retire,fullImageXchgDxData,
        ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageXchgDxConsumed,fullImageFreshByteConsumed,Prefetch.consume,
        fullImageXchgDxDecoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
        fullImageXchgDxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,InterruptControl.chooseBoundary,
        sampling,ready.noNmi,ready.noIntr,ready.noTrap]
  cases queued <;> exact ⟨rfl,rfl,ready.owner,rfl,ready.noReset,ready.previousReset,ready.boundary,ready.idle,ready.acknowledge,
    rfl,ready.noNmi,ready.noIntr,ready.noTrap,noGrant,decision⟩

end SlispCompiler.Correctness
