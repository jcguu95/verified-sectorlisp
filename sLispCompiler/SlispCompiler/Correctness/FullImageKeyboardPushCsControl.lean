import SlispCompiler.Correctness.FullImageKeyboardQueuePrefixCpuSteps
import SlispCompiler.Correctness.FullImageKeyboardPushSegmentReady
import SlispCompiler.Correctness.FullImageRead21InterruptFrames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual keyboard PUSH CS preserves token/queue RAM and naturally retains1F.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_push_cs_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {scratch : Nat} {token : List Byte} {keyboardCursor : Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (ds : before.bus.machine.arch.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=2)
    (lower : 2≤(before.bus.machine.arch.regs .sp).toNat) (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final=fullImageKeyboardPushSegmentReturned .cs profiles before ∧
      final.bus.machine.arch=fullImageKeyboardPushSegmentArch .cs before.bus.machine.arch ∧
      final.bus.machine.arch.ip=3 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.prefetch.bytes=[0x1f] ∧ final.bus.machine.prefetch.nextOffset=4 ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have code0 : before.bus.machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 2)=0x0e := by
    apply BitVec.eq_of_toNat_eq;simpa [fullImageKeyboardQueueBytes] using keyboard.code 2 (by decide)
  have code1 : before.bus.machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 3)=0x1f := by
    apply BitVec.eq_of_toNat_eq;simpa [fullImageKeyboardQueueBytes] using keyboard.code 3 (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=fullImageKeyboardPushSegmentOpcode .cs := by
    unfold fullImageRetCodeAddress;rw [quiet.cursor,entry,cs];exact code0
  have run := fullImage_keyboard_push_segment_event_step .cs profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform
    quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  let final := fullImageKeyboardPushSegmentReturned .cs profiles before
  have arch : final.bus.machine.arch=fullImageKeyboardPushSegmentArch .cs before.bus.machine.arch := rfl
  obtain ⟨queue,cursor,sp,_,segments,memory,flags,ip⟩ := fullImage_keyboard_push_segment_returned_frame .cs profiles before
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    change (BusAccess.Target.memory (fullImageRetCodeAddress before.bus.machine)).aligned=true
    unfold fullImageRetCodeAddress;rw [quiet.cursor,entry,cs];rfl
  have highByte : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x1f := by
    unfold fullImageRetCodeWord fullImageRetCodeAddress
    rw [quiet.cursor,entry,cs,fullImageRam_read16_highByte]
    have next : SectorLisp.X86.physical fullImageKeyboardQueueSegment 2+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 3 := rfl
    rw [next];exact code1
  have finalQueue : final.bus.machine.prefetch.bytes=[0x1f] := by rw [queue];simp [fullImageRetFreshConsumed,aligned,highByte]
  have finalCursor : final.bus.machine.prefetch.nextOffset=4 := by rw [cursor];simp [fullImageRetFreshConsumed,aligned,quiet.cursor,entry]
  let stored := SectorLisp.X86.storeWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2) (before.bus.machine.arch.segments .cs)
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
  exact ⟨final,_,run,fullImage_keyboard_push_segment_returned_core .cs profiles before quiet.cursor opcode,rfl,arch,
    by rw [ip,entry];rfl,sp,segments,flags,finalQueue,finalCursor,tokenPost,callers,
    fullImage_keyboard_push_segment_returned_ready .cs profiles before quiet.toNativeReady,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_cs_control
