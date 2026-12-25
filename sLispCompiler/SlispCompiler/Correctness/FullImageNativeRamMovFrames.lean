import SlispCompiler.Correctness.FullImageNativeRamMovCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_ram_mov_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (kind : FullImageNativeRamMovKind) (before : InputControl.State Memory) :
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch = fullImageNativeRamMovArch kind before.bus.machine.arch ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.prefetch = (fullImageNativeFourConsumed queued before.bus.machine site).prefetch ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .ax (fullImageNativeRamMovValue kind before.bus.machine.arch)).regs ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch.ip = before.bus.machine.arch.ip+4 ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).world = before.bus.machine.arch.memory ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeRamMovReturned,fullImageNativeRamMovRetired,fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_ram_mov_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (kind : FullImageNativeRamMovKind) (before : InputControl.State Memory) :
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.mode = .running ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).previousReset = before.previousReset ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).phase = before.phase ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.locked = false ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeRamMovReturned,fullImageNativeRamMovRetired,fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_ram_mov_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (kind : FullImageNativeRamMovKind) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.arch.flags
      (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.pending
      (fullImageNativeRamMovReturned kind queued profiles site before).bus.machine.recognition
      (fullImageNativeRamMovReturned kind queued profiles site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeRamMovReturned,fullImageNativeRamMovRetired,fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,fullImageNativeRamMovDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageNativeRamMovArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_ram_mov_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (kind : FullImageNativeRamMovKind) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeRamMovReturned kind queued profiles site before).bus
      (fullImageNativeRamMovReturned kind queued profiles site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeRamMovReturned,fullImageNativeRamMovRetired,fullImageNativeRamMovData,fullImageNativeFourConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageNativeRamMovDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant

theorem fullImage_native_ram_mov_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (kind : FullImageNativeRamMovKind)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeRamMovReturned kind queued profiles site before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_ram_mov_returned_frame profiles queued site kind before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_native_ram_mov_returned_control profiles queued site kind before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_native_ram_mov_returned_noGrant profiles queued site kind before pre.unlocked pre.noGrant,
    fullImage_native_ram_mov_returned_decision profiles queued site kind before pre.noNmi pre.noIntr pre.noTrap⟩

/-- Arbitrary-word MOV execution preserves full source/resources and actual
control while retaining exactly the RAM-derived prefetch state. -/
theorem fullImage_native_ram_mov_execution (queued : Bool) {site : Nat} {kind : FullImageNativeRamMovKind}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (bytes : FullImageNativeRamMovBytes kind before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+4≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x8b] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (fullImageNativeRamMovInstruction kind) 4 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageNativeFourConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeRamMovReturned kind queued profiles site before
  have run := fullImage_native_ram_mov_event_step kind queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued platform ready
  have core := fullImage_native_ram_mov_returned_core kind queued profiles site before bytes entry
  have cpu := fullImage_native_ram_mov_returned_cpu kind queued profiles site before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_ram_mov_returned_frame profiles queued site kind before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_register_frame memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl)
    (by rw [regs];rfl) (by rw [regs];rfl) direction
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,cpu,arch.trans (fullImage_native_ram_mov_arch _ _),common,loaded,prefetch,words,
    fullImage_native_ram_mov_returned_ready queued profiles site kind before ready⟩

end SlispCompiler.Correctness
