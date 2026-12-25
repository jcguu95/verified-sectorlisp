import SlispCompiler.Correctness.FullImageQueuedPushDiEvents
import SlispCompiler.Correctness.FullImageKeyboardQueuePrefixCpuSteps
import SlispCompiler.Correctness.FullImageKeyboardPushSegmentReady
import SlispCompiler.Correctness.FullImageRead21InterruptFrames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual queued keyboard PUSH DI preserves token/queue RAM and returns a fresh boundary.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queued_push_di_ready (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageQueuedPushDiReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_queued_push_di_returned_control profiles before
  obtain ⟨_,_,_,_,_,_,flags,_⟩ := fullImage_queued_push_di_returned_frame profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,
    pre.noIntr,(congrArg (fun f : Flags => f.trap) flags).trans pre.noTrap,
    fullImage_queued_push_di_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_queued_push_di_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

theorem fullImage_keyboard_save_di_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {scratch : Nat} {token : List Byte} {keyboardCursor : Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (ds : before.bus.machine.arch.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=1)
    (queueIn : before.bus.machine.prefetch.bytes=[0x57]) (cursorIn : before.bus.machine.prefetch.nextOffset=2)
    (lower : 2≤(before.bus.machine.arch.regs .sp).toNat) (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final=fullImageQueuedPushDiReturned profiles before ∧
      final.bus.machine.arch=fullImageQueuedPushDiArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=2 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=2 ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have run := fullImage_queued_push_di_event_step profiles haltProfile waitProfile queueIn ready.owner platform
    ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  let final := fullImageQueuedPushDiReturned profiles before
  have arch : final.bus.machine.arch=fullImageQueuedPushDiArch before.bus.machine.arch := rfl
  obtain ⟨queue,cursor,sp,_,segments,memory,flags,ip⟩ := fullImage_queued_push_di_returned_frame profiles before
  have finalQueue : final.bus.machine.prefetch.bytes=[] := by rw [queue];rfl
  have finalCursor : final.bus.machine.prefetch.nextOffset=2 := by rw [cursor];exact cursorIn
  have finalIp : final.bus.machine.arch.ip=2 := by rw [ip,entry];rfl
  have decoded := fullImage_keyboard_queue_loaded_site_decode .saveDi keyboard.code cs entry
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨_,_,decoded,.base false (.base (.base (.core (.push (.reg .di))))) 1 before.bus.machine.arch⟩
  let stored := SectorLisp.X86.storeWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2) (before.bus.machine.arch.regs .di)
  have storedMemory : final.bus.machine.arch.memory=stored.memory := memory
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have address : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp-2)).toNat=
      31744+(before.bus.machine.arch.regs .sp).toNat-2 := by rw [ss,SectorLisp.X86.physical_boot_toNat,offset];omega
  have frame : FullImageScratchFrame before.bus.machine.arch stored 2 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro point outside
    change SectorLisp.X86.write16 _ _ _ point=_
    exact SectorLisp.X86.write16_interval_frame
      (lower:=31744+(before.bus.machine.arch.regs .sp).toNat-2) (upper:=31744+(before.bus.machine.arch.regs .sp).toNat)
      (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) outside
  have storedKeyboard : FullImageKeyboardEnvironment stored world keyboardCursor :=
    ⟨fullImage_scratch_keyboard_queue frame keyboard.queue rfl,fullImage_scratch_keyboard_code frame keyboard.code,
      fullImage_scratch_keyboard_vector frame lower keyboard.vector,
      fullImage_teletype_stub_stack_store keyboard.stub ss (by rw [offset];omega) _⟩
  have finalKeyboard := storedKeyboard.memory_frame storedMemory
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    have bounded : scratch+i<65536 := by have h:=tokenRep.bound;omega
    have point : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
      rw [ds,SectorLisp.X86.physical_boot_toNat];simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounded,Nat.add_assoc]
    rw [segments,storedMemory,frame.bytes _ (Or.inr (by rw [point];omega))]
    exact tokenRep.bytes i inside
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have point : (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,SectorLisp.X86.physical_boot_toNat]
    have next := SectorLisp.X86.address_next_toNat (show (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) offset).toNat+1<1048576 by rw [point];have h:=offset.isLt;omega)
    unfold SectorLisp.X86.loadWord SectorLisp.X86.read16
    rw [segments,storedMemory,frame.bytes _ (Or.inr (by rw [point];omega)),frame.bytes _ (Or.inr (by rw [next,point];omega))]
  exact ⟨final,_,run,core,rfl,arch,
    finalIp,sp,segments,flags,finalQueue,finalCursor,tokenPost,callers,
    (fullImage_keyboard_queued_push_di_ready profiles before ready).fresh finalQueue (finalCursor.trans finalIp.symm),finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_save_di_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queued_push_di_ready
