import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageNativeApplicationMovSiAxKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeApplicationPopAxBridge
import SlispCompiler.Correctness.FullImageNativeApplicationMoveAxKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual compiled +46 MOVSI/POPAX/MOVAX executes to CALL334 at+52.
All internal queues, arguments and SP+2 are outputs, not assumed histories.
Loaded BIOS bytes follow the actual RAM frame.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_middle_keyboard_bios_events (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {head tail localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+46))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+46))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+52) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (site+49)%2=0 then [0xe8] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+52+(if (site+49)%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨moved,moveEvent,moveRun,moveCpu,moveBios,moveIP,moveSP,moveSI,moveCommon,moveData,moveWords,moveQueue,moveCursor,moveReady,moveStub,moveKeyboard⟩ :=
    fullCompile_native_application_mov_si_ax_keyboard_bios_events world profiles haltProfile waitProfile compiled nodeBound original notQuote notCond found
      pre stub keyboard data entry queue next platform ready
  let popQueued := decide ((site+46)%2=1)
  have popQueue : moved.bus.machine.prefetch.bytes=if popQueued then [0x58] else [] := by simpa [popQueued] using moveQueue
  have popCursor : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+48+(if popQueued then 1 else 0)) := by simpa [popQueued] using moveCursor
  have popOdd : popQueued=true → (site+48)%2=1 := by intro h;have := of_decide_eq_true h;omega
  obtain ⟨bound,first,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond moveCommon.nativeCode found
  have fixed : moved.bus.machine.arch.segments .cs=0x2000 := by rw [moveCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have popOpcode : moved.bus.machine.arch.memory (SectorLisp.X86.physical (moved.bus.machine.arch.segments .cs) moved.bus.machine.arch.ip)=0x58 := by
    rw [moveCommon.codeSegment,moveIP];exact middle 2 0x58 (by simp [wordBytes])
  have cursorWord : moved.bus.machine.prefetch.nextOffset=moved.bus.machine.arch.ip+(if popQueued then 1 else 0) := by
    rw [moveIP,popCursor]
    cases popQueued
    · simp
    · simpa using (BitVec.ofNat_add_ofNat (n:=16) (site+48) 1).symm
  obtain ⟨popEvent,popRun,popCpu,popBios,popCommon,popData,popWords,popReady⟩ :=
    fullImage_native_application_pop_ax_bios_events popQueued world profiles haltProfile waitProfile moveCommon moveData
      (by rw [moveSP];exact upper) popOpcode popQueue cursorWord platform {moveReady with inputs:=rfl}
  let popped := fullImageNativeApplicationPopAxReturned popQueued profiles moved
  have popArch : popped.bus.machine.arch=fullImageFreshPopAxArch moved.bus.machine.arch := fullImage_native_application_pop_ax_arch popQueued profiles moved
  have popStub : FullImageTeletypeStubLoaded popped.bus.machine.arch :=
    moveStub.memory_frame (by rw [popArch];rfl)
  have popKeyboard : FullImageKeyboardEnvironment popped.bus.machine.arch world keyboardCursor :=
    moveKeyboard.memory_frame (by rw [popArch];rfl)
  have popIP : popped.bus.machine.arch.ip=BitVec.ofNat 16 (site+49) := by
    rw [popArch];change moved.bus.machine.arch.ip+1=_;rw [moveIP]
    simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) (site+48) 1)
  have popSP : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [popArch];change moved.bus.machine.arch.regs .sp+2=_;rw [moveSP]
  have popSI : popped.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := by
    rw [popArch];exact moveSI
  have successor : moved.bus.machine.arch.memory (SectorLisp.X86.physical (moved.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+48)+1)))=0xb8 := by
    rw [moveCommon.codeSegment];simpa [Nat.add_assoc] using middle 3 0xb8 (by simp [wordBytes])
  have popNatural := fullImage_native_application_pop_ax_returned_queue popQueued profiles moved (site+48) 0xb8 fixed (by omega) popCursor popOdd successor
  let axQueued := decide ((site+48)%2=0)
  have axQueue : popped.bus.machine.prefetch.bytes=if axQueued then [0xb8] else [] := by simpa [axQueued] using popNatural.1
  have axCursor : popped.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+49+(if axQueued then 1 else 0)) := by simpa [axQueued,Nat.add_assoc] using popNatural.2
  have axOdd : axQueued=true → (site+49)%2=1 := by intro h;have := of_decide_eq_true h;omega
  obtain ⟨final,axEvent,axRun,axCore,axCpu,axBios,axIP,axSP,axValue,axSI,axCommon,axData,axWords,axQueueOut,axCursorOut,axReady,axStub,axKeyboard⟩ :=
    fullCompile_native_application_move_ax_keyboard_bios_events axQueued world profiles haltProfile waitProfile compiled nodeBound original notQuote notCond found
      popCommon popStub popKeyboard popData popIP axQueue axCursor axOdd platform {popReady with inputs:=rfl}
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ (SectorLisp.X86.ArchitectureCore.base_step_lift moveCpu)
      (.succ (SectorLisp.X86.ArchitectureCore.base_step_lift popCpu) (.succ axCore (.zero _)))
  have bios := SectorLisp.X86.bios_execution_append moveBios (SectorLisp.X86.bios_execution_append popBios axBios)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (axWords offset).trans ((popWords offset).trans (moveWords offset))
  exact ⟨final,_,.next moveRun (.next popRun (.next axRun (.refl _))),core,by simpa using bios,axIP,axSP.trans popSP,
    axValue,axSI.trans popSI,axCommon,axData,words,axQueueOut,axCursorOut,moveReady.trans (popReady.trans axReady),axStub,axKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_middle_keyboard_bios_events
