import SlispCompiler.Correctness.FullImageNativeApplicationPush3KeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeApplicationMoveDiKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeCallEvlisChildMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeApplicationPush3SavedBiosEvents
import SlispCompiler.Correctness.FullImageNativeApplicationMoveDiBiosEvents
import SlispCompiler.Correctness.FullImageNativeCallEvlisBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual native PUSH3/MOVDI/CALL223 plus full source Evlis reaches+46.
The CALL queue and DI argument are derived, not supplied. This proof uses only the specific source Evlis child implementation, suitable
for the Evlis child induction hypothesis in the full mutual resource proof. Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_evlis_prelude_child_moving_keyboard_bios_events
    (queued auxiliary : Bool) (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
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
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (child : FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment value observations sourceReserve worldBefore worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit (15912+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+37))
    (itemsBound : SectorLisp.X86.PtrInHeap input.eval.data.next items)
    (staticBound : image.initialHeap.size≤input.eval.data.next)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x52] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+37)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ input items localEnvironment output value observations ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+46) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧ SectorLisp.X86.PtrInHeap output.eval.data.next value ∧
      FullImageCallPre image output final.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .ax ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .cx ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4)=before.bus.machine.arch.regs .dx ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨prepared,pushEvents,pushRun,pushCore,pushBios,pushIP,pushSP,pushCommon,pushData,pushWords,savedAX,savedCX,savedDX,pushQueue,pushCursor,pushReady,pushStub,pushKeyboard⟩ :=
    fullCompile_native_application_push3_saved_keyboard_bios_events queued worldBefore profiles haltProfile waitProfile compiled nodeBound original notQuote notCond found
      pre stub keyboard data entry queue next oddQueued platform ready
  let moveQueued := decide ((site+39)%2=0)
  have moveQueue : prepared.bus.machine.prefetch.bytes=if moveQueued then [0xbf] else [] := by simpa [moveQueued] using pushQueue
  have moveCursor : prepared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+40+(if moveQueued then 1 else 0)) := by simpa [moveQueued] using pushCursor
  have moveOdd : moveQueued=true → (site+40)%2=1 := by intro h;have := of_decide_eq_true h;omega
  obtain ⟨moved,moveEvent,moveRun,moveCore,moveBios,moveIP,moveSP,moveDI,moveCommon,moveData,moveWords,moveQueueOut,moveCursorOut,moveReady,moveStub,moveKeyboard⟩ :=
    fullCompile_native_application_move_di_keyboard_bios_events moveQueued worldBefore profiles haltProfile waitProfile compiled nodeBound original notQuote notCond found
      pushCommon pushStub pushKeyboard pushData pushIP moveQueue moveCursor moveOdd platform {pushReady with inputs:=rfl}
  let callQueued := decide ((site+40)%2=0)
  have callQueue : moved.bus.machine.prefetch.bytes=if callQueued then [0xe8] else [] := by simpa [callQueued] using moveQueueOut
  have callCursor : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+43+(if callQueued then 1 else 0)) := by simpa [callQueued] using moveCursorOut
  have callOdd : callQueued=true → (site+43)%2=1 := by intro h;have := of_decide_eq_true h;omega
  obtain ⟨final,count,callEvents,finalCursor,callRun,callCore,callBios,meaning,ip,sp,ax,resultBound,common,loaded,boundary,callWords,quiet,finalStub,finalKeyboard⟩ :=
    fullCompile_native_application_call223_evlis_child_moving_keyboard_bios_events callQueued auxiliary worldBefore worldAfter profiles haltProfile waitProfile
      compiled nodeBound original notQuote notCond found source observed child invariant moveCommon moveStub moveKeyboard moveData moveIP moveDI itemsBound staticBound
      callQueue callCursor callOdd platform {moveReady with inputs:=rfl}
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 := sp.trans (moveSP.trans pushSP)
  have number : (prepared.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-6 := by
    rw [pushSP];exact SectorLisp.X86.word_decrement_toNat _ 6 (by have := pre.room.lower;omega)
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (callWords offset (by rw [moveSP,number];omega) bounded).trans ((moveWords offset).trans (pushWords offset above bounded))
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .ax := by
    rw [sp,moveSP]
    exact (callWords _ (by rw [moveSP];exact Nat.le_refl _) pushCommon.room.upper).trans ((moveWords _).trans savedAX)
  have plus2 : (prepared.bus.machine.arch.regs .sp+2).toNat=(prepared.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];rw [number];have := pre.room.upper;omega
  have plus4 : (prepared.bus.machine.arch.regs .sp+4).toNat=(prepared.bus.machine.arch.regs .sp).toNat+4 := by
    simp only [BitVec.toNat_add,show (4 : Word).toNat=4 by decide];rw [number];have := pre.room.upper;omega
  have keptCX : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .cx := by
    rw [sp,moveSP]
    exact (callWords _ (by rw [moveSP,plus2];omega) (by rw [plus2,number];have := pre.room.upper;have := pre.room.lower;omega)).trans
      ((moveWords _).trans savedCX)
  have keptDX : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4)=before.bus.machine.arch.regs .dx := by
    rw [sp,moveSP]
    exact (callWords _ (by rw [moveSP,plus4];omega) (by rw [plus4,number];have := pre.room.upper;have := pre.room.lower;omega)).trans
      ((moveWords _).trans savedDX)
  have bios := SectorLisp.X86.bios_execution_append pushBios (SectorLisp.X86.bios_execution_append moveBios callBios)
  have core := fullImageGcArchitectureCore_steps_trans pushCore (fullImageGcArchitectureCore_steps_trans (.succ moveCore (.zero _)) callCore)
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans pushRun (.next moveRun callRun),core,by simpa using bios,meaning,ip,stack,ax,resultBound,
    common,loaded,boundary,callers,saved,keptCX,keptDX,{quiet with inputs:=quiet.inputs.trans (moveReady.inputs.trans pushReady.inputs)},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_evlis_prelude_child_moving_keyboard_bios_events
