import SlispCompiler.Correctness.FullImageKeyboardCacheMovParse
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Real fresh MOV BP,AX retirement preserves actual RAM-derived queue and
all control needed for the following CALL. Aided by Muse Spark and Codex. -/
def fullImageKeyboardCacheMovData (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageKeyboardCacheMovConsumed before.bus.machine site}
    before.bus.machine.arch.memory []
def fullImageKeyboardCacheMovRetired (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles fullImageKeyboardCacheMovDecoded.instruction before.bus.machine
    (fullImageKeyboardCacheMovData site before) (fullImageKeyboardCacheMovArch before.bus.machine.arch)
def fullImageKeyboardCacheMovReturned (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageKeyboardCacheMovRetired profiles site before) before.inputs

theorem fullImage_keyboard_cache_mov_event_step
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory} {site : Nat}
    (bytes : FullImageKeyboardCacheMovBytes before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageKeyboardCacheMovEvents before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageKeyboardCacheMovReturned profiles site before)) := by
  let parsed := fullImageKeyboardCacheMovParsed before.bus.machine site bytes fixed bound quiet.queue next quiet.owner
  have dataArch : (fullImageKeyboardCacheMovData site before).bus.machine.arch=before.bus.machine.arch := by
    by_cases even : site%2=0
    all_goals simp only [fullImageKeyboardCacheMovData,fullImageKeyboardCacheMovConsumed,even,ite_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageKeyboardCacheMovRetired profiles site before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageKeyboardCacheMovData site before) (fullImageKeyboardCacheMovArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageKeyboardCacheMovDecoded.instruction
          (fullImageKeyboardCacheMovData site before).bus.machine.arch _ _ _ _
        rw [dataArch];exact fullImage_keyboard_cache_mov_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageKeyboardCacheMovRetired profiles site before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_keyboard_cache_mov_returned_frame (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch=fullImageKeyboardCacheMovArch before.bus.machine.arch ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.prefetch=(fullImageKeyboardCacheMovConsumed before.bus.machine site).prefetch ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.regs .bp=before.bus.machine.arch.regs .ax ∧
    (∀ reg,reg≠.bp → (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    (fullImageKeyboardCacheMovReturned profiles site before).inputs=before.inputs ∧
    (fullImageKeyboardCacheMovReturned profiles site before).world=before.bus.machine.arch.memory := by
  by_cases even : site%2=0
  all_goals simp only [fullImageKeyboardCacheMovReturned,fullImageKeyboardCacheMovRetired,fullImageKeyboardCacheMovData,
    fullImageKeyboardCacheMovConsumed,even,ite_true,ite_false]
  all_goals refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  all_goals intro reg apart;change (if reg=.bp then before.bus.machine.arch.regs .ax else before.bus.machine.arch.regs reg)=before.bus.machine.arch.regs reg;exact ite_eq_right apart

theorem fullImage_keyboard_cache_mov_returned_control (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.mode=.running ∧
    (fullImageKeyboardCacheMovReturned profiles site before).previousReset=before.previousReset ∧
    (fullImageKeyboardCacheMovReturned profiles site before).phase=before.phase ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.locked=false ∧
    (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  by_cases even : site%2=0
  all_goals simp only [fullImageKeyboardCacheMovReturned,fullImageKeyboardCacheMovRetired,fullImageKeyboardCacheMovData,
    fullImageKeyboardCacheMovConsumed,even,ite_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_cache_mov_returned_decision (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false) (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.arch.flags
      (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.pending
      (fullImageKeyboardCacheMovReturned profiles site before).bus.machine.recognition
      (fullImageKeyboardCacheMovReturned profiles site before).inputs.intr=.executeNext := by
  by_cases even : site%2=0
  all_goals simp only [fullImageKeyboardCacheMovReturned,fullImageKeyboardCacheMovRetired,fullImageKeyboardCacheMovData,
    fullImageKeyboardCacheMovConsumed,even,ite_true,ite_false]
  all_goals cases sampling : profiles.trapSampling <;>
    simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageKeyboardCacheMovDecoded,fullImageKeyboardCacheMovArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
      InterruptControl.chooseBoundary,SectorLisp.X86.execute,SectorLisp.X86.writeOperand,SectorLisp.X86.readOperand,
      SectorLisp.X86.setIp,SectorLisp.X86.setReg,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_cache_mov_returned_noGrant (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageKeyboardCacheMovReturned profiles site before).bus
      (fullImageKeyboardCacheMovReturned profiles site before).inputs.hold=none := by
  by_cases even : site%2=0
  all_goals simp only [fullImageKeyboardCacheMovReturned,fullImageKeyboardCacheMovRetired,fullImageKeyboardCacheMovData,
    fullImageKeyboardCacheMovConsumed,even,ite_true,ite_false]
  all_goals simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageKeyboardCacheMovDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_keyboard_cache_mov_returned_ready (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageKeyboardCacheMovReturned profiles site before) := by
  obtain ⟨_,_,_,memory,flags,_,_,_,inputs,world⟩ := fullImage_keyboard_cache_mov_returned_frame profiles site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_keyboard_cache_mov_returned_control profiles site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    (congrArg (fun f : Flags => f.trap) flags).trans pre.noTrap,
    fullImage_keyboard_cache_mov_returned_noGrant profiles site before pre.unlocked pre.noGrant,
    fullImage_keyboard_cache_mov_returned_decision profiles site before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_returned_ready
