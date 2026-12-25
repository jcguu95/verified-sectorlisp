import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual96 XCHG AX,SI with fresh or naturally queued fetch and retirement.
Aided by Muse Spark and Codex. -/
def fullImageRead20XchgDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .xchg .word (.reg .ax) (.reg .si)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageRead20XchgArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .ax .si) 1 before

/-- Register XCHG reads both original values before either write. -/
theorem fullImage_read20_xchg_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1
      fullImageRead20XchgDecoded.instruction before before.memory []
      (fullImageRead20XchgArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .ax) (.reg .si)
      (before.regs .ax) (before.regs .si) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .ax (before.regs .si))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .ax (before.regs .si)) .si (before.regs .ax))
      trivial (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Read.wordRegister .si before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .si) before.memory)
      (OperandBus.Write.wordRegister .si (before.regs .ax) before.memory))


def fullImageRead20XchgConsumed (queued : Bool) (machine : Machine) : Machine :=
  if queued then Prefetch.consume machine [] .firstByte else fullImageRetFreshConsumed machine
def fullImageRead20XchgEvents (queued : Bool) (machine : Machine) : List PrefetchBus.Event :=
  if queued then [.consumed true 0x96] else fullImageFreshOpcodeEvents machine 0x96
def fullImageRead20XchgParsed (queued : Bool) (machine : Machine)
    (queue : machine.prefetch.bytes=if queued then [0x96] else [])
    (opcode : queued=false → machine.arch.memory (fullImageRetCodeAddress machine)=0x96) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRead20XchgConsumed queued machine) machine.arch.memory machine.arch.memory := {
  events:=fullImageRead20XchgEvents queued machine
  bytes:=[0x96]
  decoded:=fullImageRead20XchgDecoded
  actualParse:=rfl
  exhausted:=rfl
  read:=by
    cases queued
    · simp only [Bool.false_eq_true,↓reduceIte] at queue
      exact fullImage_fresh_opcode_read machine 0x96 queue (opcode rfl) owner
    · simp only [↓reduceIte] at queue
      exact PrefetchBus.ReadBytes.consume true machine _ _ _ 0x96 [] [] [] queue (PrefetchBus.ReadBytes.done false _ _) }
def fullImageRead20XchgData (queued : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageRead20XchgConsumed queued before.bus.machine} before.bus.machine.arch.memory []
def fullImageRead20XchgRetired (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageRead20XchgDecoded.instruction before.bus.machine
    (fullImageRead20XchgData queued before) (fullImageRead20XchgArch before.bus.machine.arch)
def fullImageRead20XchgReturned (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead20XchgRetired queued profiles before) before.inputs
theorem fullImage_read20_xchg_event_step (queued : Bool) {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x96] else [])
    (opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x96)
    (ready : FullImageNativeEventReady before before) (platform : environment.platform=OperandBus.ramPlatform) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead20XchgEvents queued before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImageRead20XchgReturned queued profiles before)) := by
  let parsed := fullImageRead20XchgParsed queued before.bus.machine queue opcode ready.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageRead20XchgRetired queued profiles before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed ready.idle ready.acknowledge
      none [] (fullImageRead20XchgData queued before) (fullImageRead20XchgArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ ready.noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageRead20XchgDecoded.instruction
          (fullImageRead20XchgConsumed queued before.bus.machine).arch _ _ _ _
        have same : (fullImageRead20XchgConsumed queued before.bus.machine).arch=before.bus.machine.arch := by cases queued <;> rfl
        rw [same];exact fullImage_read20_xchg_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by refine ⟨ready.noReset,ready.previousReset,?_⟩;rw [ready.running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageRead20XchgRetired queued profiles before) before.inputs canOperate ready.boundary ready.running ready.decision epoch)
theorem fullImage_read20_xchg_returned_frame (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageRead20XchgReturned queued profiles before).bus.machine.arch=fullImageRead20XchgArch before.bus.machine.arch ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.prefetch=(fullImageRead20XchgConsumed queued before.bus.machine).prefetch ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageRead20XchgReturned queued profiles before).world=before.bus.machine.arch.memory ∧
    (fullImageRead20XchgReturned queued profiles before).inputs=before.inputs := by
  cases queued <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem fullImage_read20_xchg_returned_control (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageRead20XchgReturned queued profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.mode = .running ∧
    (fullImageRead20XchgReturned queued profiles before).previousReset = before.previousReset ∧
    (fullImageRead20XchgReturned queued profiles before).phase = before.phase ∧
    (fullImageRead20XchgReturned queued profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead20XchgReturned queued profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.locked = false ∧
    (fullImageRead20XchgReturned queued profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by cases queued <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_xchg_returned_decision (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead20XchgReturned queued profiles before).bus.machine.arch.flags
      (fullImageRead20XchgReturned queued profiles before).bus.machine.pending (fullImageRead20XchgReturned queued profiles before).bus.machine.recognition
      (fullImageRead20XchgReturned queued profiles before).inputs.intr = .executeNext := by
  cases queued <;> cases sampling : profiles.trapSampling <;>
    simp [fullImageRead20XchgReturned,InputControl.afterInstruction,fullImageRead20XchgRetired,fullImageRead20XchgConsumed,ExecutionPhases.retire,fullImageRead20XchgData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageRetFreshConsumed,Prefetch.consume,fullImageRead20XchgDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageRead20XchgArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read20_xchg_returned_noGrant (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead20XchgReturned queued profiles before).bus (fullImageRead20XchgReturned queued profiles before).inputs.hold = none := by
  cases queued <;> simpa [BusControl.grantDecision,fullImageRead20XchgReturned,InputControl.afterInstruction,fullImageRead20XchgRetired,fullImageRead20XchgConsumed,
    ExecutionPhases.retire,fullImageRead20XchgData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageRetFreshConsumed,
    fullImageRead20XchgDecoded,Prefetch.consume,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_read20_xchg_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageRead20XchgReturned queued profiles before) := by
  obtain ⟨_,_,memory,_,flags,world,inputs⟩ := fullImage_read20_xchg_returned_frame queued profiles before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_read20_xchg_returned_control queued profiles before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,
    reset.trans pre.previousReset,phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,
    unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,(congrArg (fun f => f.trap) flags).trans pre.noTrap,
    fullImage_read20_xchg_returned_noGrant queued profiles before pre.unlocked pre.noGrant,
    fullImage_read20_xchg_returned_decision queued profiles before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_action
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_event_step
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_returned_control
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_read20_xchg_returned_ready
