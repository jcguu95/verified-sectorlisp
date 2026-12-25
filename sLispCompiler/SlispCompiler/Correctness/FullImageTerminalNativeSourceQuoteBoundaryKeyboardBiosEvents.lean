import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalNativeSourceQuoteBodyBiosEvents
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeSourceCurrentGuardRejectFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceQuoteBodyLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceLiveHeaderBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceStackBoundary
import SlispCompiler.Correctness.FullImageEvalAtomSourceLiveBiosEvents
import SlispCompiler.Correctness.FullImageCurrentDataFrame

/- Actual source QUOTE success path: header, body and caller form one run.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The actual successful word guard selects a constructed fifteen-event
QUOTE run. The result comes from the current semantic argument cell, and RET
reaches the original caller word. The rejecting guard remains a separate
fallback obligation, not an assumed successful history. -/
theorem fullCompile_native_source_quote_boundary_keyboard_return_bios_events_terminal
    (world : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext)
    (printer : AssemblyPrinter.PrintContext) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat}
    {keyboardCursor : SectorLisp.X86.Word}
    {tail localEnvironment arguments result rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (.atom 12,tail))
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (argumentWord : SectorLisp.X86.encodePtr arguments=BitVec.ofNat 16 (pointerWord tail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ reject final events,
      lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 15 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 15 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 15 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell node) localEnvironment semantic result [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit (childReserve+2) localEnvironment ∧
      FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      (DataBytesLoaded image before.bus.machine.arch → DataBytesLoaded image final.bus.machine.arch) ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have stackUpper := pre.room.upper
  obtain ⟨head,actualTail,reject,header,headerEvents,actualOriginal,rejectFound,headerRun,headerCPU,headerCore,headerBios,
      headerArch,headerIP,headerSI,headerSP,headerAX,headerCommon,headerWords,headerQuiet,headerBytes,headerCursor⟩ :=
    fullCompile_native_source_header_current_live_bios_events world profiles haltProfile waitProfile compiled nodeBound pre floor covered
      found entry queue next cell word platform ready
  have same := Option.some.inj (actualOriginal.symm.trans original)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst head;subst actualTail
  have carZero : ((SectorLisp.X86.encodePtr (.atom 12)-BitVec.ofNat 16 (pointerWord (.atom 12)))==0)=true := by
    simp [SectorLisp.X86.encodePtr,pointerWord]
  have cdrZero : ((SectorLisp.X86.encodePtr arguments-BitVec.ofNat 16 (pointerWord tail))==0)=true :=
    (nativeSource_word_sub_zero _ _).mpr argumentWord
  simp only [carZero,cdrZero,Bool.true_and,ite_true] at headerCPU headerCore headerBios headerIP headerSI headerSP headerCommon headerBytes headerCursor
  obtain ⟨actual,actualFound,base,window⟩ := fullCompile_nativeSourceQuoteBody compiled node tail nodeBound original
  have sameSite : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image header.bus.machine.arch (site+37)
      (([0xbf]++wordBytes (pointerWord tail))++[0x8b,0x85,0,0,0xc3]) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes,List.append_assoc] using window) headerCommon.nativeCode
  have opcode : header.bus.machine.arch.memory (SectorLisp.X86.physical (header.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+37)))=0xbf := by
    rw [headerCommon.codeSegment];simpa only [Nat.add_zero] using literal 0 0xbf (by simp [wordBytes])
  let queued : Bool := decide (site%2=0)
  have bodyQueue : header.bus.machine.prefetch.bytes=if queued then [0xbf] else [] := by
    rw [headerBytes,opcode]
    by_cases even : site%2=0
    · simp [queued,even]
    · have odd : site%2=1 := by omega
      simp [queued,odd]
  have bodyCursor : header.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)) := by
    rw [headerCursor]
    by_cases even : site%2=0
    · simp [queued,even]
    · have odd : site%2=1 := by omega
      simp [queued,odd]
  have oddQueued : queued=true → (site+37)%2=1 := by
    intro h;have even := of_decide_eq_true h;simp [Nat.add_mod,even]
  obtain ⟨final,bodyEvents,bodyRun,bodyCore,bodyCPU,bodyBios,bodyArch,bodyIP,bodySP,bodySI,bodyAX,common,bodyWords,bodyQuiet⟩ :=
    fullCompile_native_source_quote_body_live_bios_events_terminal world queued profiles haltProfile waitProfile compiled nodeBound original
      headerCommon found headerIP bodyQueue bodyCursor oddQueued
      platform {headerQuiet with inputs:=rfl}
  have fields := SectorLisp.X86.assembly_fetch_words headerCommon.representation.runtime.evaluation argumentCell
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result := by
    rw [bodyAX,←argumentWord];exact fields.2.1
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [bodyIP,headerSP]
    exact headerWords _ (by omega) (by omega)
  have cpu : SectorLisp.X86.RuntimeCore.Steps 15 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans headerCPU bodyCPU
  have core : SectorLisp.X86.ArchitectureCore.Steps 15 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans headerCore bodyCore
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    {headerQuiet.trans bodyQuiet.toNativeReady with queue:=bodyQuiet.queue,cursor:=bodyQuiet.cursor}
  have headerBoundary : FullImageStackBoundary header.bus.machine.arch := by
    rw [headerArch];exact boundary.native_source_header compiled pre (.atom 12) tail node site reject
  have finalBoundary := headerBoundary.ss_words (headerCommon.dataSegment.trans headerCommon.stackSegment.symm)
    (common.dataSegment.trans common.stackSegment.symm) bodyWords
  have dataFrame (loaded : DataBytesLoaded image before.bus.machine.arch) : DataBytesLoaded image final.bus.machine.arch := by
    have headerData : DataBytesLoaded image header.bus.machine.arch := by
      rw [headerArch];exact loaded.native_source_header compiled pre floor (.atom 12) tail node site reject
    exact headerData.ss_words headerCommon.stackSegment common.stackSegment bodyWords
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [number];omega)
    (before.bus.machine.arch.regs .si)
  have pushed : FullImageTeletypeStubLoaded (nativeSourceCellAfterPush before.bus.machine.arch) := stored.memory_frame rfl
  have pushKeyboard : FullImageKeyboardEnvironment (nativeSourceCellAfterPush before.bus.machine.arch) world keyboardCursor :=
    (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=before.bus.machine.arch.regs .si)
      ss (by rw [number];omega)).memory_frame rfl
  have headerKeyboard : FullImageKeyboardEnvironment header.bus.machine.arch world keyboardCursor := by
    rw [headerArch]
    exact pushKeyboard.memory_frame (nativeSourceHeaderFinal_memory_segments (.atom 12) tail node site reject before.bus.machine.arch).1
  have headerStub : FullImageTeletypeStubLoaded header.bus.machine.arch := by
    rw [headerArch];exact pushed.memory_frame (nativeSourceHeaderFinal_memory_segments (.atom 12) tail node site reject before.bus.machine.arch).1
  have bodyMemory : final.bus.machine.arch.memory=header.bus.machine.arch.memory := by rw [bodyArch];rfl
  exact ⟨reject,final,_,rejectFound,RunControl.steps_trans headerRun bodyRun,core,cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,AssemblyConcrete.Eval.quoted cell argumentCell,
    ax,fields.1.1,ip,by rw [bodySP,headerSP],bodySI.trans headerSI,common,finalBoundary,
    fun offset above bounded => (bodyWords offset).trans (headerWords offset above bounded),quiet,dataFrame,headerStub.memory_frame bodyMemory,headerKeyboard.memory_frame bodyMemory⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_source_quote_boundary_keyboard_return_bios_events_terminal
