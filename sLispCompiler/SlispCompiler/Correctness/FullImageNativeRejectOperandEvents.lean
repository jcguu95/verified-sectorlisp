import SlispCompiler.Correctness.FullImageNativeMoveAxQueue
import SlispCompiler.Correctness.FullImageQueuedPopSiEvents
import SlispCompiler.Correctness.FullImageNativeSourceMovePopBios
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_native_move_ax_returned_cpu (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) (bytes : FullImageNativeMoveAxBytes before.bus.machine site immediate)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeMoveAxReturned queued profiles site immediate before).bus.machine.arch := by
  rw [fullImage_native_move_ax_returned_arch,fullImage_native_move_ax_arch]
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0xb8,(BusAccess.lowByte immediate).toNat,(BusAccess.highByte immediate).toNat] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1,address 2]
    simp only [Nat.add_zero,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_move_ax_core_decode immediate ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact fullImageCons_base_cpu decoded


def fullImageNativePopSiReturned (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  if queued then fullImageQueuedPopSiReturned profiles before else fullImageFreshPopSiReturned profiles before

/-- Both real fresh and queued POP SI paths consume their actual input queue,
read SS:SP and retire to the same canonical CPU state. -/
theorem fullImage_native_pop_si_execution (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x5e] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageNativePopSiReturned queued profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch world world [] ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageNativePopSiReturned queued profiles before).bus.machine.arch limit (reserve+2) localEnvironment ∧
      DataBytesLoaded image (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      FullImageNativeEventReady before (fullImageNativePopSiReturned queued profiles before) ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.prefetch.bytes=
        (if queued then [] else (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes) ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.prefetch.nextOffset=
        (if queued then before.bus.machine.prefetch.nextOffset else (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset) := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x5e] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+(0#16)))).toNat]=[94]
    rw [BitVec.add_zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x5e]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.base (.core (.pop .si)))),1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have arch : (fullImageNativePopSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch := by cases queued <;> rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact ⟨_,1,decoded,.base false _ _ _⟩
  have common : FullImageCallPre image semantic (fullImageNativePopSiReturned queued profiles before).bus.machine.arch limit (reserve+2) localEnvironment := by rw [arch];exact pre.pop_si_restore upper
  have loaded : DataBytesLoaded image (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact data
  cases queued
  · simp only [Bool.false_eq_true,↓reduceIte,BitVec.add_zero] at queue next
    have nextIP : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := next.trans (BitVec.add_zero _)
    have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5e := by rw [fullImageRetCodeAddress,nextIP];exact opcode
    have run := fullImage_fresh_pop_si_event_step profiles haltProfile waitProfile queue actual ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_fresh_pop_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_pop_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePopSiReturned false profiles before) :=
      ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_fresh_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_fresh_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,common,loaded,quiet,bytes,cursor⟩
  · simp only [↓reduceIte] at queue next
    have run := fullImage_queued_pop_si_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_queued_pop_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_queued_pop_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePopSiReturned true profiles before) :=
      ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_queued_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_queued_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,common,loaded,quiet,bytes,cursor⟩
end SlispCompiler.Correctness
