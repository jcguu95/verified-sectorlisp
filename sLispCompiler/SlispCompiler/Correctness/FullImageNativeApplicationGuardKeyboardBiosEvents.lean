import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeSourceLiveHeaderBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceMatchingFields
import SlispCompiler.Correctness.FullImageNativeApplicationPushBytes
import SlispCompiler.Correctness.FullImageNativeSourceGuardFrames
import SlispCompiler.Correctness.FullImageCurrentDataFrame
/- Actual matching application CAR/CDR guards with the real PUSH SI RAM frame and POP SI supply the native+37 contract.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_native_application_guard_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment currentHead currentTail : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (function,arguments))
    (notQuote : (function==.atom 12)=false) (notCond : (function==.atom 18)=false)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤reserve)
    (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (matched : (((SectorLisp.X86.encodePtr currentHead-BitVec.ofNat 16 (pointerWord function))==0) &&
      ((SectorLisp.X86.encodePtr currentTail-BitVec.ofNat 16 (pointerWord arguments))==0))=true)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    currentHead=function ∧ currentTail=arguments ∧
    AssemblyLisp.fetch semantic.eval (.cell node)=some (function,arguments) ∧
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 12 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 12 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 12 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if site%2=1 then [] else [0x52]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if site%2=1 then 0 else 1)) ∧
      (site%2≠1 → (site+37)%2=1) ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have identities := fullCompile_native_source_matching_fields compiled original pre staticBound cell matched
  have floor : 4098≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have restoredReserve : reserve-2+2=reserve := by omega
  obtain ⟨head,tail,reject,final,events,actualOriginal,rejectFound,run,cpu,core,bios,arch,ip,si,sp,ax,common,words,quiet,bytes,cursor⟩ :=
    fullCompile_native_source_header_current_live_bios_events (childReserve:=reserve-2) world profiles haltProfile waitProfile
      compiled nodeBound pre floor (by omega) found entry queue next cell word platform ready
  have same := Option.some.inj (actualOriginal.symm.trans original)
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  dsimp at heads tails
  subst head;subst tail
  have guards := Bool.and_eq_true_iff.mp matched
  simp only [guards.1,guards.2,ite_true] at cpu core bios
  simp only [matched,ite_true] at ip si sp common bytes cursor
  rw [restoredReserve] at common
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    rw [arch];exact data.native_source_header compiled pre floor function arguments node site reject
  have push := fullCompile_native_application_push_bytes compiled nodeBound original notQuote notCond common.nativeCode found common.codeSegment
  rw [push.2.1] at bytes
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have decrement : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [decrement];have := pre.room.upper;omega)
    (before.bus.machine.arch.regs .si)
  have pushed : FullImageTeletypeStubLoaded (nativeSourceCellAfterPush before.bus.machine.arch) := stored.memory_frame rfl
  have finalStub : FullImageTeletypeStubLoaded final.bus.machine.arch := by
    rw [arch]
    exact pushed.memory_frame (nativeSourceHeaderFinal_memory_segments function arguments node site reject before.bus.machine.arch).1
  have pushKeyboard : FullImageKeyboardEnvironment (nativeSourceCellAfterPush before.bus.machine.arch) world keyboardCursor :=
    (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=before.bus.machine.arch.regs .si) ss
      (by rw [decrement];have := pre.room.upper;omega)).memory_frame rfl
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
    rw [arch]
    exact pushKeyboard.memory_frame (nativeSourceHeaderFinal_memory_segments function arguments node site reject before.bus.machine.arch).1
  exact ⟨identities.1,identities.2.1,identities.2.2,final,events,run,cpu,core,bios,ip,
    by simpa [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell] using ax matched,
    si,sp,common,loaded,words,quiet,bytes,cursor,(by intro h;omega),finalStub,finalKeyboard⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_guard_keyboard_bios_events
