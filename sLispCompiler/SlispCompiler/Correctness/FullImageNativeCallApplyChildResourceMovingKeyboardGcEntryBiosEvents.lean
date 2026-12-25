import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeCallResourceBiosEvents
import SlispCompiler.Correctness.FullImageNativeJumpExecutionResourcesBiosEvents
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageSourceEnvironmentResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual compiled CALL334 and checked JMP448 invoke only the specific
Apply source child, preserving the original caller reserve and loaded firmware.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_call334_child_resource_moving_keyboard_gc_entry_bios_events
    (queued : Bool)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit sourceReserve spareReserve : Nat}
    {function tail values localEnvironment result : Ptr} {keyboardCursor : SectorLisp.X86.Word}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (function,tail))
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (notQuote : (function==.atom 12)=false) (notCond : (function==.atom 18)=false)
    (child : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output
      function values localEnvironment result observations sourceReserve worldBefore worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (staticBound : image.initialHeap.size≤input.eval.data.next)
    (pre : FullImageCallPre image input before.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+52))
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap input.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap input.eval.data.next values)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+52+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+52)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      final.bus.machine.arch.ip=448 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧ SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      FullImageExecutionPre image output final.bus.machine.arch limit (15906+sourceReserve+spareReserve) ∧
      FullImageGcPaddingPre image output final.bus.machine.arch limit (15906+sourceReserve+spareReserve) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨callee,events0,run0,cpu0,core0,bios0,arch0,ip0,sp0,saved0,queue0,cursor0,world0,inputs0,
    pre0,data0,boundary0,words0,quiet0⟩ :=
    fullCompile_native_application_call_source_resource_bios_events true queued worldBefore profiles haltProfile waitProfile
      compiled nodeBound original notQuote notCond pre data found pre.codeSegment entry queue next oddQueued platform ready
  have frame := native_nearCall_state_frame before.bus.machine.arch (site+52) 334
  have operator0 : callee.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function := by
    rw [arch0];exact (frame.2.2.2.2.1 .ax (by decide)).trans operatorWord
  have values0 : callee.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values := by
    rw [arch0];exact (frame.2.2.2.2.1 .si (by decide)).trans valuesWord
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have decrement : (callee.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp0];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by
      rw [←sp0,decrement];have := pre.room.lower;have := pre.room.upper;omega)
    (BitVec.ofNat 16 (site+55))
  have stub0 : FullImageTeletypeStubLoaded callee.bus.machine.arch := stored.memory_frame (by rw [arch0];rfl)
  have storedKeyboard := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=BitVec.ofNat 16 (site+55)) ss
    (by rw [←sp0,decrement];have := pre.room.lower;have := pre.room.upper;omega)
  have keyboard0 : FullImageKeyboardEnvironment callee.bus.machine.arch worldBefore keyboardCursor :=
    storedKeyboard.memory_frame (by rw [arch0];rfl)
  obtain ⟨returned,count,events1,finalCursor,run1,core1,bios1,meaning,post,data1,keyboard1⟩ :=
    child spareReserve callee keyboardCursor pre0 stub0 data0 keyboard0 ip0 operator0 values0 functionBound valuesBound
      (by rw [decrement];have := pre.room.lower;have := pre.room.upper;omega) staticBound invariant platform {quiet0 with inputs:=rfl}
  have sp1 := post.returnSP
  have ip1 := post.returnIP
  have ax1 := post.resultWord
  have resultBound := post.resultBound
  have words1 := post.callerWords
  have quiet1 := post.quiet
  have stub1 := post.firmware
  have stack : returned.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [sp1,sp0];exact BitVec.sub_add_cancel _ _
  have returnIP : returned.bus.machine.arch.ip=BitVec.ofNat 16 (site+55) := ip1.trans saved0
  have restored := pre.atomic_same_sp_execution post.common stack (AssemblyConcrete.apply_atomic_fields meaning)
  obtain ⟨final,events2,run2,core2,bios2,ip2,regs2,segments2,memory2,pre2,data2,boundary2,words2,quiet2⟩ :=
    fullCompile_native_application_gc_entry_execution_bios_events worldAfter profiles haltProfile waitProfile compiled nodeBound original
      notQuote notCond found restored data1 returnIP platform {quiet1 with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append bios0 (SectorLisp.X86.bios_execution_append bios1 bios2)
  refine ⟨final,1+(count+1),_,finalCursor,RunControl.steps_trans run0 (RunControl.steps_trans run1 run2),
    fullImageGcArchitectureCore_steps_trans core0 (fullImageGcArchitectureCore_steps_trans core1 core2),
    ?_,meaning,ip2,(congrFun regs2 .sp).trans stack,(congrFun regs2 .ax).trans ax1,?_,pre2,pre2.toGcPaddingPre,
    data2,stub1.memory_frame memory2,?_,{quiet2 with inputs:=quiet2.inputs.trans (quiet1.inputs.trans quiet0.inputs)},keyboard1.memory_frame memory2⟩
  · simpa only [List.nil_append,List.append_nil] using bios
  · exact resultBound
  · intro offset above bounded
    exact (words2 offset).trans ((words1 offset (by rw [decrement];omega) bounded).trans (words0 offset above bounded))
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_call334_child_resource_moving_keyboard_gc_entry_bios_events
