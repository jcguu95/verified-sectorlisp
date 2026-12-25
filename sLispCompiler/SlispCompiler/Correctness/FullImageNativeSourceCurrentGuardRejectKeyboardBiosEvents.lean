import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeSourceLiveHeaderBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceRejectFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceGuardFrames
import SlispCompiler.Correctness.FullImageCurrentDataFrame

/- All current CAR/CDR rejections restore the caller and reach fresh label5 with loaded firmware from the actual saved-SI store.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_native_source_current_guard_reject_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat}
    {keyboardCursor : SectorLisp.X86.Word}
    {head tail localEnvironment currentHead currentTail : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (rejected : (((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) &&
      ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0))=false)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ label5 final events,
      lookupLabel image.labels 5=.ok label5 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 13 else 9) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 13 else 9) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 13 else 9) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 label5 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have floor : 4098≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have restoredReserve : reserve-2+2=reserve := by omega
  obtain ⟨actualHead,actualTail,reject,header,headerEvents,actualOriginal,rejectFound,headerRun,headerCPU,headerCore,headerBios,
      headerArch,headerIP,headerSI,headerSP,headerAX,headerCommon,headerWords,headerReady,headerBytes,headerCursor⟩ :=
    fullCompile_native_source_header_current_live_bios_events (childReserve:=reserve-2) world profiles haltProfile waitProfile
      compiled nodeBound pre floor (by omega) found entry quiet.queue quiet.cursor cell word platform quiet.toNativeReady
  have same := Option.some.inj (actualOriginal.symm.trans original)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst actualHead;subst actualTail
  have countEq : (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then
      if ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then 12 else 10 else 6)=
      (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 10 else 6) := by
    cases first : ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) <;>
      cases second : ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) <;>
      simp_all
  rw [countEq] at headerCPU headerCore headerBios
  simp only [rejected,Bool.false_eq_true,ite_false] at headerIP headerSP headerCommon headerBytes headerCursor
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have headerUpper : (header.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [headerSP,number];have := pre.room.upper;omega
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [number];have := pre.room.upper;omega)
    (before.bus.machine.arch.regs .si)
  have pushed : FullImageTeletypeStubLoaded (nativeSourceCellAfterPush before.bus.machine.arch) := stored.memory_frame rfl
  have pushKeyboard : FullImageKeyboardEnvironment (nativeSourceCellAfterPush before.bus.machine.arch) world keyboardCursor :=
    (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=before.bus.machine.arch.regs .si)
      ss (by rw [number];have := pre.room.upper;omega)).memory_frame rfl
  have headerKeyboard : FullImageKeyboardEnvironment header.bus.machine.arch world keyboardCursor := by
    rw [headerArch]
    exact pushKeyboard.memory_frame (nativeSourceHeaderFinal_memory_segments head tail node site reject before.bus.machine.arch).1
  have headerStub : FullImageTeletypeStubLoaded header.bus.machine.arch := by
    rw [headerArch];exact pushed.memory_frame (nativeSourceHeaderFinal_memory_segments head tail node site reject before.bus.machine.arch).1
  obtain ⟨label5,labelFound,final,tailEvents,tailRun,tailCore,tailCPU,tailBios,ip,ax,sp,si,common,tailWords,tailQuiet,tailStub,tailMemory⟩ :=
    fullCompile_native_source_reject_firmware_bios_events world profiles haltProfile waitProfile compiled nodeBound headerCommon headerStub rejectFound headerIP headerUpper
      platform {headerReady.fresh headerBytes headerCursor with inputs:=rfl}
  rw [restoredReserve] at common
  have restoredSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [sp,headerSP];exact BitVec.sub_add_cancel _ _
  have car := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre (childReserve:=reserve-2) (by omega) cell word
  have cdr := fullCompile_native_source_current_cdr_guard (head:=head) (tail:=tail) (site:=site) compiled pre (childReserve:=reserve-2) (by omega) cell word
  have failed : nativeSourceGuardPassed head tail site before.bus.machine.arch=false := by
    rw [nativeSourceGuardPassed,car.2,cdr];exact rejected
  have guardArch : header.bus.machine.arch=nativeSourceGuardFinal head tail site reject before.bus.machine.arch := by
    rw [headerArch]
    cases first : (nativeSourceHeader4 head before.bus.machine.arch).flags.zero
    · simp only [nativeSourceHeaderFinal,nativeSourceGuardFinal,first,Bool.false_eq_true,ite_false]
    · have second := failed
      rw [nativeSourceGuardPassed,first,Bool.true_and] at second
      simp only [nativeSourceHeaderFinal,nativeSourceGuardFinal,first,second,ite_true,Bool.false_eq_true,ite_false]
  have saved : SectorLisp.X86.loadWord header.bus.machine.arch .ss (header.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by
    rw [guardArch];exact (nativeSourceGuardFinal_saved head tail site reject before.bus.machine.arch).2
  have headerData : DataBytesLoaded image header.bus.machine.arch := by
    rw [headerArch];exact data.native_source_header compiled pre floor head tail node site reject
  have loaded : DataBytesLoaded image final.bus.machine.arch :=
    headerData.ss_words headerCommon.stackSegment common.stackSegment tailWords
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (tailWords offset).trans (headerWords offset above bounded)
  have count : (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 10 else 6)+3=
      (if ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then 13 else 9) := by
    cases first : ((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) <;> rfl
  exact ⟨label5,final,headerEvents++tailEvents,labelFound,RunControl.steps_trans headerRun tailRun,
    by rw [←count];exact fullImageConsCpu_steps_trans headerCPU tailCPU,
    by rw [←count];exact fullImageGcArchitectureCore_steps_trans headerCore tailCore,
    by rw [←count];simpa using SectorLisp.X86.bios_execution_append headerBios tailBios,
    ip,ax,restoredSP,si.trans saved,common,loaded,fullCompile_initial_stack_boundary compiled loaded common.dataSegment,callers,
    {tailQuiet with inputs:=tailQuiet.inputs.trans headerReady.inputs},tailStub,headerKeyboard.memory_frame tailMemory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_source_current_guard_reject_keyboard_bios_events
