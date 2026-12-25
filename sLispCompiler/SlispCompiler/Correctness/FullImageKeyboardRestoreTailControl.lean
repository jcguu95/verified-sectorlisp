import SlispCompiler.Correctness.FullImageKeyboardCursorStoreControl
import SlispCompiler.Correctness.FullImageFreshPopDiEvents
import SlispCompiler.Correctness.FullImageKeyboardPopDsEvents
import SlispCompiler.Correctness.FullImageIretEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Real restoreDI/restoreDS/dynamic IRET from actual handler RAM.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_restore_di_ready (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageFreshPopDiReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_pop_di_returned_control profiles before
  obtain ⟨_,_,_,_,_,_,flags,_⟩ := fullImage_fresh_pop_di_returned_frame profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    (congrArg (fun f : Flags => f.trap) flags).trans pre.noTrap,
    fullImage_fresh_pop_di_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_fresh_pop_di_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

theorem fullImage_keyboard_restore_tail_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {source : ArchitecturalState} {scratch : Nat} {token : List Byte} {keyboardCursor : Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment) (entry : before.bus.machine.arch.ip=16)
    (tokenRep : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source before.bus.machine.arch.memory) scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=3 ∧ SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.iretData (SectorLisp.X86.RuntimeCore.execute false (.popSegment .ds) 1
        (SectorLisp.X86.execute (.pop .di) 1 before.bus.machine.arch)) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments .ss=before.bus.machine.arch.segments .ss ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧ final.inputs=before.inputs ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source final.bus.machine.arch.memory) scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have code16 : before.bus.machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 16)=0x5f :=
    BitVec.eq_of_toNat_eq (keyboard.code 16 (by decide))
  have code17 : before.bus.machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 17)=0x1f :=
    BitVec.eq_of_toNat_eq (keyboard.code 17 (by decide))
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5f := by
    unfold fullImageRetCodeAddress;rw [quiet.cursor,entry,cs];exact code16
  let one := fullImageFreshPopDiReturned profiles before
  have step1 := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform
    quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core1 := fullImage_fresh_pop_di_returned_core profiles before quiet.cursor opcode
  obtain ⟨queue1,cursor1,_,_,segments1,memory1,_,ip1⟩ := fullImage_fresh_pop_di_returned_frame profiles before
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    change (BusAccess.Target.memory (fullImageRetCodeAddress before.bus.machine)).aligned=true
    unfold fullImageRetCodeAddress;rw [quiet.cursor,entry,cs];rfl
  have highByte : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x1f := by
    unfold fullImageRetCodeWord fullImageRetCodeAddress
    rw [quiet.cursor,entry,cs,fullImageRam_read16_highByte,
      show SectorLisp.X86.physical fullImageKeyboardQueueSegment 16+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 17 by rfl]
    exact code17
  have oneQueue : one.bus.machine.prefetch.bytes=[0x1f] := by rw [queue1];simp [fullImageRetFreshConsumed,aligned,highByte]
  have oneCursor : one.bus.machine.prefetch.nextOffset=18 := by rw [cursor1];simp [fullImageRetFreshConsumed,aligned,quiet.cursor,entry]
  have oneIp : one.bus.machine.arch.ip=17 := by rw [ip1,entry];rfl
  have ready1 := fullImage_keyboard_restore_di_ready profiles before quiet.toNativeReady
  let two := fullImageKeyboardPopDsReturned profiles one
  have step2 := fullImage_keyboard_pop_ds_event_step profiles haltProfile waitProfile oneQueue ready1.owner platform ready1.world ready1.running
    ready1.noReset ready1.previousReset ready1.boundary ready1.idle ready1.acknowledge ready1.decision ready1.noGrant
  have decoded2 := fullImage_keyboard_queue_loaded_site_decode .restoreDs
    (keyboard.memory_frame memory1).code (by rw [segments1];exact cs) oneIp
  have core2 : SectorLisp.X86.ArchitectureCore.Step one.bus.machine.arch two.bus.machine.arch :=
    ⟨_,_,decoded2,.base false (.popSegment .ds) 1 one.bus.machine.arch⟩
  obtain ⟨queue2,cursor2,_,_,segments2,memory2,_,ip2⟩ := fullImage_keyboard_pop_ds_returned_frame profiles one
  have twoIp : two.bus.machine.arch.ip=18 := by rw [ip2,oneIp];rfl
  have twoCursor : two.bus.machine.prefetch.nextOffset=two.bus.machine.arch.ip := by rw [cursor2,oneCursor,twoIp]
  have ready2 := fullImage_keyboard_pop_ds_returned_ready profiles one {ready1 with inputs:=rfl}
  have quiet2 := ready2.fresh queue2 twoCursor
  have twoMemory : two.bus.machine.arch.memory=before.bus.machine.arch.memory := memory2.trans memory1
  have keyboard2 := keyboard.memory_frame twoMemory
  have cs2 : two.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment := by
    rw [segments2 .cs (by decide),segments1];exact cs
  have opcode3 : two.bus.machine.arch.memory (fullImageRetCodeAddress two.bus.machine)=0xcf := by
    unfold fullImageRetCodeAddress;rw [twoCursor,twoIp,cs2]
    exact BitVec.eq_of_toNat_eq (keyboard2.code 18 (by decide))
  let final := FullImageIret.returned profiles two
  have step3 := FullImageIret.event_step profiles haltProfile waitProfile platform {quiet2 with inputs:=rfl} opcode3
  obtain ⟨arch3,_,_,_,queue3,cursor3⟩ := FullImageIret.returned_frame profiles two
  have decoded3 := fullImage_keyboard_queue_loaded_site_decode .iret keyboard2.code cs2 twoIp
  have core3 : SectorLisp.X86.ArchitectureCore.Step two.bus.machine.arch final.bus.machine.arch := by
    rw [arch3];exact ⟨_,_,decoded3,.iret 1 two.bus.machine.arch⟩
  have actual : final.bus.machine.arch=SectorLisp.X86.iretData (SectorLisp.X86.RuntimeCore.execute false (.popSegment .ds) 1
      (SectorLisp.X86.execute (.pop .di) 1 before.bus.machine.arch)) := arch3
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [actual];rfl
  have ss : final.bus.machine.arch.segments .ss=before.bus.machine.arch.segments .ss := by rw [actual];rfl
  have ax : final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax := by rw [actual];rfl
  have tokenPost : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory source final.bus.machine.arch.memory) scratch token := by rw [memory];exact tokenRep
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,ss]
  exact ⟨final,_,.next step1 (.next step2 (.next step3 (.refl _))),rfl,
    .succ core1 (.succ core2 (.succ core3 (.zero _))),actual,memory,ss,ax,rfl,queue3,cursor3,tokenPost,words,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_restore_di_ready
#print axioms SlispCompiler.Correctness.fullImage_keyboard_restore_tail_control
