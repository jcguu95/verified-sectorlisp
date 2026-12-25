import SlispCompiler.Correctness.FullImageTerminalNativeApplicationGuardEvents
import SlispCompiler.Correctness.FullImageTerminalLabel5ApplicationSourceEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageNativeApplicationGuardChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageLabel5ApplicationChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceCurrentGuardRejectKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Every actual original CAR/CDR guard outcome for a current application
uses its specific Evlis/Apply source children. Rejected guards take the actual
label5/runtime route; accepted guards identify the original fields.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_current_application_total_child_resource_source_moving_keyboard_bios_events_terminal
    (auxiliary : Bool)
    (worldBefore worldMiddle worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {originalHead originalTail function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (originalHead,originalTail))
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (cell : AssemblyLisp.fetch input.eval (.cell node)=some (function,arguments))
    (sequenced : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input arguments localEnvironment argumentsOut values firstEvents evlisReserve)
    (applied : SectorLisp.X86.RuntimeApplyResourceBudget policy limit argumentsOut function values localEnvironment current result secondEvents applyReserve)
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy current result)
    (gcCapacity : ∀ tree,Represents current.eval.data.heap result tree → current.eval.data.next+tree.cells<8192)
    (firstObserved : SectorLisp.X86.observeBiosEvents worldBefore firstEvents=some worldMiddle)
    (child : FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input argumentsOut arguments localEnvironment values firstEvents evlisReserve worldBefore worldMiddle)
    (applyChild : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      argumentsOut current function values localEnvironment result secondEvents applyReserve worldMiddle worldAfter)
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit
      (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  cases passed : (((SectorLisp.X86.encodePtr function-BitVec.ofNat 16 (pointerWord originalHead))==0) &&
      ((SectorLisp.X86.encodePtr arguments-BitVec.ofNat 16 (pointerWord originalTail))==0))
  · obtain ⟨label5,middle,headEvents,labelFound,headRun,headCpu,headCore,headBios,middleIP,middleAX,middleSP,middleSI,
      middleCommon,middleData,middleBoundary,headWords,headQuiet,middleStub,middleKeyboard⟩ :=
      fullCompile_native_source_current_guard_reject_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled nodeBound original
        pre stub keyboard data (by omega) found entry cell word passed platform quiet
    obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,meaning,post,finalKeyboard⟩ :=
      fullCompile_label5_application_child_resource_source_moving_keyboard_bios_events_terminal auxiliary worldBefore worldMiddle worldAfter profiles haltProfile waitProfile
        compiled cell sequenced applied notQuote notCond sourceGc gcFits gcCapacity firstObserved child applyChild staticBound invariant
        middleCommon middleStub middleKeyboard middleData labelFound middleIP middleAX
        (SectorLisp.X86.ptrInHeap_mono staticBound (by change node<image.initialHeap.size;exact nodeBound))
        (Nat.lt_trans nodeBound (fullCompile_initial_heap_word_capacity compiled)) platform {headQuiet with inputs:=rfl}
    have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
      rw [post.returnIP,middleSP];exact headWords _ (Nat.le_refl _) pre.room.upper
    have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
    exact ⟨final,_,_,finalCursor,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,
      by simpa using SectorLisp.X86.bios_execution_append headBios tailBios,meaning,
      ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,
        fun offset above bounded => (post.callerWords offset (by rw [middleSP];exact above) bounded).trans (headWords offset above bounded),
        {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,finalKeyboard⟩
  · have fields := fullCompile_native_source_matching_fields compiled original pre staticBound cell passed
    have matchingOriginal : image.initialHeap.toList[node]?=some (function,arguments) := by
      rw [fields.1,fields.2.1];exact original
    exact fullCompile_native_application_guard_child_resource_source_moving_keyboard_bios_events_terminal auxiliary
      worldBefore worldMiddle worldAfter profiles haltProfile waitProfile compiled nodeBound matchingOriginal found cell sequenced applied
      notQuote notCond sourceGc gcFits gcCapacity firstObserved child applyChild staticBound invariant pre stub keyboard data entry word
      quiet.queue quiet.cursor platform quiet.toNativeReady
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_current_application_total_child_resource_source_moving_keyboard_bios_events_terminal
