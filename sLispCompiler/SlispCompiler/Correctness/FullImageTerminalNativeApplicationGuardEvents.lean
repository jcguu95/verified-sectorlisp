import SlispCompiler.Correctness.FullImageTerminalNativeApplicationSourceEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageNativeApplicationChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeApplicationGuardKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- The actual native application from its matching native guard through full Evlis, middle,
Apply, JMP448 and tight GC returns its original caller with the source-collected
result. The specific Evlis and Apply child duties remain explicit; no global Eval oracle
or successful machine history is assumed. Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_guard_child_resource_source_moving_keyboard_bios_events_terminal
    (auxiliary : Bool)
    (worldBefore worldMiddle worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (function,arguments))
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
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have notQuoteBool : (function==.atom 12)=false := by simp [notQuote]
  have notCondBool : (function==.atom 18)=false := by simp [notCond]
  have matched : (((SectorLisp.X86.encodePtr function-BitVec.ofNat 16 (pointerWord function))==0) &&
      ((SectorLisp.X86.encodePtr arguments-BitVec.ofNat 16 (pointerWord arguments))==0))=true := by
    cases function <;> cases arguments <;> simp [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,pointerWord]
  obtain ⟨sameHead,sameTail,sourceCell,prepared,guardEvents,guardRun,guardCpu,guardCore,guardBios,guardIP,guardAX,guardSI,guardSP,
    guardCommon,guardData,guardWords,guardReady,guardQueue,guardCursor,guardOdd,guardStub,guardKeyboard⟩ :=
    fullCompile_native_application_guard_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled nodeBound original notQuoteBool notCondBool
      pre stub keyboard data (by omega) staticBound found entry queue next cell word matched platform ready
  let queued := decide (site%2≠1)
  have queue0 : prepared.bus.machine.prefetch.bytes=if queued then [0x52] else [] := by
    have parity : site%2=1 ∨ site%2=0 := by omega
    rcases parity with odd | even
    · simpa [queued,odd] using guardQueue
    · simpa [queued,even] using guardQueue
  have next0 : prepared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)) := by
    have parity : site%2=1 ∨ site%2=0 := by omega
    rcases parity with odd | even
    · simpa [queued,odd] using guardCursor
    · simpa [queued,even] using guardCursor
  have odd0 : queued=true → (site+37)%2=1 := by intro h;exact guardOdd (of_decide_eq_true h)
  obtain ⟨final,count,bodyEvents,finalCursor,bodyRun,bodyCore,bodyBios,meaning,post,finalKeyboard⟩ :=
    fullCompile_native_application_child_resource_source_moving_keyboard_bios_events_terminal queued auxiliary
      worldBefore worldMiddle worldAfter profiles haltProfile waitProfile compiled nodeBound original found cell sequenced applied notQuote notCond sourceGc
      gcFits gcCapacity firstObserved child applyChild staticBound invariant guardCommon guardStub guardKeyboard guardData guardIP queue0 next0 odd0 platform {guardReady with inputs:=rfl}
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,guardSP];exact guardWords _ (Nat.le_refl _) pre.room.upper
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,guardSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (post.callerWords offset (by rw [guardSP];exact above) bounded).trans (guardWords offset above bounded)
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans guardRun bodyRun,fullImageGcArchitectureCore_steps_trans guardCore bodyCore,
    by simpa using SectorLisp.X86.bios_execution_append guardBios bodyBios,meaning,
    ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans guardReady.inputs}⟩,post.firmware⟩,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_guard_child_resource_source_moving_keyboard_bios_events_terminal
