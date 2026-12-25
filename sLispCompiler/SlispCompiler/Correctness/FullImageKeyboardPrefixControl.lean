import SlispCompiler.Correctness.FullImageKeyboardSaveDsControl
import SlispCompiler.Correctness.FullImageKeyboardSaveDiControl
import SlispCompiler.Correctness.FullImageKeyboardPushCsControl
import SlispCompiler.Correctness.FullImageKeyboardPopDsEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Four real handler instructions share token RAM/caller/keyboard/control.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_prefix_control
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {scratch : Nat} {token : List Byte} {keyboardCursor : Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (ss : before.bus.machine.arch.segments .ss=0x7c0) (ds : before.bus.machine.arch.segments .ds=0x7c0)
    (entry : before.bus.machine.arch.ip=0)
    (lower : 6≤(before.bus.machine.arch.regs .sp).toNat) (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=4 ∧ SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=fullImageKeyboardPrivateDs before.bus.machine.arch ∧
      final.bus.machine.arch.ip=4 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      final.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment ∧ final.bus.machine.arch.segments .ds=fullImageKeyboardQueueSegment ∧
      SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory before.bus.machine.arch final.bus.machine.arch.memory) scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨one,event1,run1,core1,_,arch1,ip1,sp1,segments1,_,queue1,cursor1,token1,words1,ready1,keyboard1⟩ :=
    fullImage_keyboard_save_ds_control world profiles haltProfile waitProfile keyboard cs ss ds entry (by omega) upper tokenRep high platform quiet
  have number1 : (one.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp1];exact SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  obtain ⟨two,event2,run2,core2,_,arch2,ip2,sp2,segments2,_,queue2,cursor2,token2,words2,quiet2,keyboard2⟩ :=
    fullImage_keyboard_save_di_control world profiles haltProfile waitProfile keyboard1
      (by rw [segments1];exact cs) (by rw [segments1];exact ss) (by rw [segments1];exact ds)
      ip1 queue1 cursor1 (by rw [number1];omega) (by rw [number1];omega) token1 high platform {ready1 with inputs:=rfl}
  have number2 : (two.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    have decrement : (one.bus.machine.arch.regs .sp-2).toNat=(one.bus.machine.arch.regs .sp).toNat-2 :=
      SectorLisp.X86.word_decrement_toNat _ 2 (by rw [number1];omega)
    rw [sp2,decrement,number1];omega
  obtain ⟨three,event3,run3,core3,_,arch3,ip3,sp3,segments3,_,queue3,cursor3,token3,words3,ready3,keyboard3⟩ :=
    fullImage_keyboard_push_cs_control world profiles haltProfile waitProfile keyboard2
      (by rw [segments2,segments1];exact cs) (by rw [segments2,segments1];exact ss) (by rw [segments2,segments1];exact ds)
      ip2 (by rw [number2];omega) (by rw [number2];omega) token2 high platform {quiet2 with inputs:=rfl}
  let final := fullImageKeyboardPopDsReturned profiles three
  have run4 := fullImage_keyboard_pop_ds_event_step profiles haltProfile waitProfile queue3 ready3.owner platform ready3.world ready3.running
    ready3.noReset ready3.previousReset ready3.boundary ready3.idle ready3.acknowledge ready3.decision ready3.noGrant
  have decoded := fullImage_keyboard_queue_loaded_site_decode .privateDs keyboard3.code (by rw [segments3,segments2,segments1];exact cs) ip3
  have core4 : SectorLisp.X86.ArchitectureCore.Step three.bus.machine.arch final.bus.machine.arch :=
    ⟨_,_,decoded,.base false (.popSegment .ds) 1 three.bus.machine.arch⟩
  have popArch : final.bus.machine.arch=fullImageKeyboardPopDsArch three.bus.machine.arch := rfl
  have actual : final.bus.machine.arch=fullImageKeyboardPrivateDs before.bus.machine.arch := by
    rw [popArch,arch3,arch2,arch1];rfl
  have retained := fullImage_keyboard_queue_prefix_cpu_steps keyboard.code cs ss entry
  have finalIp : final.bus.machine.arch.ip=4 := by rw [actual];exact retained.2.1
  have finalDs : final.bus.machine.arch.segments .ds=fullImageKeyboardQueueSegment := by rw [actual];exact retained.2.2.1
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by
    rw [actual,retained.2.2.2.1,BitVec.sub_sub];rfl
  obtain ⟨queue4,cursor4,_,_,segments4,memory4,_,_⟩ := fullImage_keyboard_pop_ds_returned_frame profiles three
  have finalCs : final.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment := by
    rw [segments4 .cs (by decide),segments3,segments2,segments1];exact cs
  have tokenMemory : SectorLisp.X86.TokenPrefixRep (SectorLisp.X86.setMemory before.bus.machine.arch final.bus.machine.arch.memory) scratch token := by
    refine ⟨token3.bound,token3.nonzero,?_⟩
    intro i inside
    have bytes := token3.bytes i inside
    rw [segments3,segments2,segments1] at bytes
    change final.bus.machine.arch.memory _ = _
    change final.bus.machine.arch.memory=three.bus.machine.arch.memory at memory4
    rw [memory4];exact bytes
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have last : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord three.bus.machine.arch .ss offset := by
      unfold SectorLisp.X86.loadWord;rw [memory4,segments4 .ss (by decide)]
    exact last.trans ((words3 offset (by rw [number2];omega)).trans ((words2 offset (by rw [number1];omega)).trans (words1 offset above)))
  have finalCursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by rw [cursor4,cursor3,finalIp]
  have finalReady := fullImage_keyboard_pop_ds_returned_ready profiles three {ready3 with inputs:=rfl}
  have allReady := quiet.toNativeReady.trans (ready1.trans (quiet2.toNativeReady.trans (ready3.trans finalReady)))
  exact ⟨final,_,.next run1 (.next run2 (.next run3 (.next run4 (.refl _)))),rfl,
    .succ core1 (.succ core2 (.succ core3 (.succ core4 (.zero _)))),actual,finalIp,finalSp,finalCs,finalDs,tokenMemory,words,
    allReady.fresh queue4 finalCursor,keyboard3.memory_frame memory4⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_prefix_control
