import SlispCompiler.Correctness.FullImageEvlisLocalResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImagePrintRuntimeCallKeyboardEvents
import SlispCompiler.Correctness.FullImageSourceEvlisLocalResourceFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageNativeCallResourceBiosEvents
import SlispCompiler.Correctness.FullImageSourceEvlisLocalResourceLiveBiosEvents
import SlispCompiler.Correctness.FullImageSourceEnvironmentResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The actual compiled CALL223 constructs Evlis' return word and callee resources.
Only this source Evlis child is required; its induction hypothesis can be
passed without assuming a global Eval refinement. Source and BIOS obligations
remain explicit; no completed machine execution is supplied.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_call223_evlis_child_moving_keyboard_bios_events
    (queued _auxiliary : Bool) (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit sourceReserve spareReserve : Nat}
    {head items localEnvironment value : Ptr} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,items))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (source : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input items localEnvironment output value observations sourceReserve)
    (_observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (child : FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment value observations sourceReserve worldBefore worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+43))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (itemsBound : SectorLisp.X86.PtrInHeap input.eval.data.next items)
    (staticBound : image.initialHeap.size≤input.eval.data.next)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+43+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+43)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ input items localEnvironment output value observations ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+46) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧ SectorLisp.X86.PtrInHeap output.eval.data.next value ∧
      FullImageCallPre image output final.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨callee,callEvents,callRun,callRuntime,callCore,callBios,arch,callIP,callSP,returnWord,
    callQueue,callCursor,callWorld,callInputs,common,loaded,boundary,callers,calleeQuiet⟩ :=
    fullCompile_native_application_call_source_resource_bios_events false queued worldBefore profiles haltProfile waitProfile
      compiled nodeBound original notQuote notCond pre data found pre.codeSegment entry queue next oddQueued platform ready
  have calleeDI : callee.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items := by
    rw [arch]
    exact ((native_nearCall_state_frame before.bus.machine.arch (site+43) 223).2.2.2.2.1 .di (by decide)).trans itemsWord
  have number : (callee.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [callSP]
    exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have upper : (callee.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [number];have := pre.room.lower;have := pre.room.upper;omega
  have capacity : output.eval.data.next<8192 :=
    fullImage_evlis_resource_output_capacity source pre.representation.runtime.evaluation.heap.capacity
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have decrement : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [decrement];have := pre.room.upper;omega)
    (BitVec.ofNat 16 (site+43+3))
  have calleeStub : FullImageTeletypeStubLoaded callee.bus.machine.arch := stored.memory_frame (by rw [arch];rfl)
  have calleeKeyboard : FullImageKeyboardEnvironment callee.bus.machine.arch worldBefore keyboardCursor := by
    rw [arch]
    exact fullImage_print_nearCall_keyboard keyboard ss (by have := pre.room.lower;omega) pre.room.upper
  obtain ⟨final,count,evlisEvents,finalCursor,evlisRun,evlisCore,evlisBios,meaning,post,lastData,lastKeyboard⟩ :=
    child spareReserve callee keyboardCursor common calleeStub loaded calleeKeyboard callIP calleeDI itemsBound capacity staticBound invariant upper platform {calleeQuiet with inputs:=rfl}
  have ip := post.returnIP.trans returnWord
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [post.returnSP,callSP]
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have restored := pre.atomic_same_sp_environment post.common sp (AssemblyConcrete.evlis_atomic_fields meaning)
  have finalCallers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (post.callerWords offset (by rw [number];omega) bounded).trans (callers offset above bounded)
  have bios := SectorLisp.X86.bios_execution_append callBios evlisBios
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans callRun evlisRun,fullImageGcArchitectureCore_steps_trans callCore evlisCore,
    by simpa using bios,meaning,ip,sp,post.resultWord,post.resultBound,restored,lastData,post.boundary,finalCallers,
    {post.quiet with inputs:=post.quiet.inputs.trans calleeQuiet.inputs},post.firmware,lastKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_call223_evlis_child_moving_keyboard_bios_events
