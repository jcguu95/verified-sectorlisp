import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeApplicationPush3FirmwareBiosEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageNativeApplicationPushQueue
import SlispCompiler.Correctness.FullImageNativeApplicationPushBytes
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
theorem fullImage_native_application_push_keyboard
    (kind : NativeApplicationPushKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (world : SectorLisp.X86.BiosWorld) (keyboardCursor : SectorLisp.X86.Word)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (ss : before.bus.machine.arch.segments .ss=0x7c0)
    (lower : 2≤(before.bus.machine.arch.regs .sp).toNat)
    (upper : (before.bus.machine.arch.regs .sp).toNat+1<32768) :
    FullImageKeyboardEnvironment (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch world keyboardCursor := by
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
  have stored := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
    (value:=before.bus.machine.arch.regs kind.register) ss (by rw [number];omega)
  exact stored.memory_frame (by rw [fullImage_native_application_push_arch];cases kind <;> rfl)

/- Actual native PUSH DX/CX/AX executes from the compiler's guarded body;
refill parity constructs MOVDI's real input queue, with source-local room.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_push3_saved_keyboard_bios_events (queued : Bool) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit sourceReserve spareReserve : Nat} {head tail localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15912+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+37))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x52] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+37)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+40) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .ax ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .cx ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4)=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.prefetch.bytes=(if (site+39)%2=0 then [0xbf] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+40+(if (site+39)%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨bound,dx,cx,ax,di⟩ := fullCompile_native_application_push_bytes compiled nodeBound original notQuote notCond pre.nativeCode found pre.codeSegment
  have firstOpcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=NativeApplicationPushKind.opcode .dx := by rw [entry];exact dx
  have firstNext : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0) := by
    cases queued <;> simpa [entry,BitVec.ofNat_add_ofNat] using next
  obtain ⟨event1,run1,core1,bios1,common1,data1,words1,saved1,ready1⟩ :=
    fullCompile_native_application_push_bios_events (childReserve:=15910+sourceReserve+spareReserve) .dx queued world profiles haltProfile waitProfile
      compiled pre data (by omega) (by omega) firstOpcode queue firstNext platform ready
  let one := fullImageNativeApplicationPushReturned .dx queued profiles before
  have ss0 : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have stub1 : FullImageTeletypeStubLoaded one.bus.machine.arch :=
    fullImage_native_application_push_firmware .dx queued profiles before stub ss0 (by exact Nat.le_trans (by omega) pre.room.lower) pre.room.upper
  have keyboard1 := fullImage_native_application_push_keyboard .dx queued profiles before world keyboardCursor keyboard ss0
    (by exact Nat.le_trans (by omega) pre.room.lower) pre.room.upper
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨queue1,cursor1⟩ := fullImage_native_application_push_returned_queue .dx queued profiles before (site+37) 0x51 fixed (by omega) next oddQueued (by simpa [Nat.add_assoc] using cx)
  have ip1 : one.bus.machine.arch.ip=BitVec.ofNat 16 (site+38) := by
    rw [fullImage_native_application_push_arch]
    change before.bus.machine.arch.ip+1=_
    rw [entry];simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) (site+37) 1)
  have sp1 : one.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [fullImage_native_application_push_arch];rfl
  have number1 : (one.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp1];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  obtain ⟨bound1,dx1,cx1,ax1,di1⟩ := fullCompile_native_application_push_bytes compiled nodeBound original notQuote notCond common1.nativeCode found common1.codeSegment
  let queued1 := decide ((site+37)%2=0)
  have odd1 : queued1=true → (site+38)%2=1 := by intro h;have := of_decide_eq_true h;omega
  have q1 : one.bus.machine.prefetch.bytes=if queued1 then [NativeApplicationPushKind.opcode .cx] else [] := by
    simpa [queued1,NativeApplicationPushKind.opcode] using queue1
  have n1 : one.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+38+(if queued1 then 1 else 0)) := by
    simpa [queued1,Nat.add_assoc] using cursor1
  have next1 : one.bus.machine.prefetch.nextOffset=one.bus.machine.arch.ip+(if queued1 then 1 else 0) := by
    cases value : queued1 <;> simpa [ip1,value,BitVec.ofNat_add_ofNat] using n1
  have opcode1 : one.bus.machine.arch.memory (SectorLisp.X86.physical (one.bus.machine.arch.segments .cs) one.bus.machine.arch.ip)=NativeApplicationPushKind.opcode .cx := by rw [ip1];exact cx1
  obtain ⟨event2,run2,core2,bios2,common2,data2,words2,saved2,ready2⟩ :=
    fullCompile_native_application_push_bios_events (childReserve:=15908+sourceReserve+spareReserve) .cx queued1 world profiles haltProfile waitProfile
      compiled common1 data1 (by omega) (by omega) opcode1 q1 next1 platform {ready1 with inputs:=rfl}
  let two := fullImageNativeApplicationPushReturned .cx queued1 profiles one
  have ss1 : one.bus.machine.arch.segments .ss=0x7c0 := by
    rw [common1.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have stub2 : FullImageTeletypeStubLoaded two.bus.machine.arch :=
    fullImage_native_application_push_firmware .cx queued1 profiles one stub1 ss1 (by exact Nat.le_trans (by omega) common1.room.lower) common1.room.upper
  have keyboard2 := fullImage_native_application_push_keyboard .cx queued1 profiles one world keyboardCursor keyboard1 ss1
    (by exact Nat.le_trans (by omega) common1.room.lower) common1.room.upper
  have fixed1 : one.bus.machine.arch.segments .cs=0x2000 := by rw [common1.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨queue2,cursor2⟩ := fullImage_native_application_push_returned_queue .cx queued1 profiles one (site+38) 0x50 fixed1 (by omega) n1 odd1 (by simpa [Nat.add_assoc] using ax1)
  have ip2 : two.bus.machine.arch.ip=BitVec.ofNat 16 (site+39) := by
    rw [fullImage_native_application_push_arch]
    change one.bus.machine.arch.ip+1=_
    rw [ip1];simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) (site+38) 1)
  have sp2 : two.bus.machine.arch.regs .sp=one.bus.machine.arch.regs .sp-2 := by rw [fullImage_native_application_push_arch];rfl
  have number2 : (two.bus.machine.arch.regs .sp).toNat=(one.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp2];exact SectorLisp.X86.word_decrement_toNat (one.bus.machine.arch.regs .sp) 2 (by have := pre.room.lower;have := common1.room.lower;omega)
  obtain ⟨bound2,dx2,cx2,ax2,di2⟩ := fullCompile_native_application_push_bytes compiled nodeBound original notQuote notCond common2.nativeCode found common2.codeSegment
  let queued2 := decide ((site+38)%2=0)
  have odd2 : queued2=true → (site+39)%2=1 := by intro h;have := of_decide_eq_true h;omega
  have q2 : two.bus.machine.prefetch.bytes=if queued2 then [NativeApplicationPushKind.opcode .ax] else [] := by
    simpa [queued2,NativeApplicationPushKind.opcode] using queue2
  have n2 : two.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+39+(if queued2 then 1 else 0)) := by
    simpa [queued2,Nat.add_assoc] using cursor2
  have next2 : two.bus.machine.prefetch.nextOffset=two.bus.machine.arch.ip+(if queued2 then 1 else 0) := by
    cases value : queued2 <;> simpa [ip2,value,BitVec.ofNat_add_ofNat] using n2
  have opcode2 : two.bus.machine.arch.memory (SectorLisp.X86.physical (two.bus.machine.arch.segments .cs) two.bus.machine.arch.ip)=NativeApplicationPushKind.opcode .ax := by rw [ip2];exact ax2
  obtain ⟨event3,run3,core3,bios3,common3,data3,words3,saved3,ready3⟩ :=
    fullCompile_native_application_push_bios_events (childReserve:=15906+sourceReserve+spareReserve) .ax queued2 world profiles haltProfile waitProfile
      compiled common2 data2 (by omega) (by omega) opcode2 q2 next2 platform {ready2 with inputs:=rfl}
  let final := fullImageNativeApplicationPushReturned .ax queued2 profiles two
  have ss2 : two.bus.machine.arch.segments .ss=0x7c0 := by
    rw [common2.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have stub3 : FullImageTeletypeStubLoaded final.bus.machine.arch :=
    fullImage_native_application_push_firmware .ax queued2 profiles two stub2 ss2 (by exact Nat.le_trans (by omega) common2.room.lower) common2.room.upper
  have keyboard3 := fullImage_native_application_push_keyboard .ax queued2 profiles two world keyboardCursor keyboard2 ss2
    (by exact Nat.le_trans (by omega) common2.room.lower) common2.room.upper
  have fixed2 : two.bus.machine.arch.segments .cs=0x2000 := by rw [common2.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨queue3,cursor3⟩ := fullImage_native_application_push_returned_queue .ax queued2 profiles two (site+39) 0xbf fixed2 (by omega) n2 odd2 (by simpa [Nat.add_assoc] using di2)
  have ip3 : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+40) := by
    rw [fullImage_native_application_push_arch]
    change two.bus.machine.arch.ip+1=_
    rw [ip2];simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) (site+39) 1)
  have sp3 : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 := by
    rw [fullImage_native_application_push_arch]
    change two.bus.machine.arch.regs .sp-2=_
    rw [sp2,sp1];simp only [BitVec.sub_sub];rfl
  have ax1Eq : one.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax := by rw [fullImage_native_application_push_arch];rfl
  have ax2Eq : two.bus.machine.arch.regs .ax=one.bus.machine.arch.regs .ax := by rw [fullImage_native_application_push_arch];rfl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words3 offset (by rw [number2,number1];omega) bounded).trans ((words2 offset (by rw [number1];omega) bounded).trans (words1 offset above bounded))
  have markOffset : final.bus.machine.arch.regs .sp+2=two.bus.machine.arch.regs .sp := by
    rw [fullImage_native_application_push_arch];exact BitVec.sub_add_cancel _ _
  have envOffset : final.bus.machine.arch.regs .sp+4=one.bus.machine.arch.regs .sp := by
    rw [fullImage_native_application_push_arch];change two.bus.machine.arch.regs .sp-2+4=_
    rw [sp2];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have cx1Eq : one.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .cx := by
    rw [fullImage_native_application_push_arch];rfl
  have markSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .cx := by
    rw [markOffset];exact (words3 _ (Nat.le_refl _) common2.room.upper).trans (saved2.trans cx1Eq)
  have envSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4)=before.bus.machine.arch.regs .dx := by
    rw [envOffset]
    exact (words3 _ (by rw [number2,number1];omega) common1.room.upper).trans ((words2 _ (Nat.le_refl _) common1.room.upper).trans saved1)
  have bios := SectorLisp.X86.bios_execution_append bios1 (SectorLisp.X86.bios_execution_append bios2 bios3)
  exact ⟨final,_,.next run1 (.next run2 (.next run3 (.refl _))),.succ core1 (.succ core2 (.succ core3 (.zero _))),
    by simpa using bios,ip3,sp3,common3,data3,words,saved3.trans (ax2Eq.trans ax1Eq),markSaved,envSaved,
    by simpa [Nat.add_assoc] using queue3,by simpa [Nat.add_assoc] using cursor3,
    {ready3 with inputs:=ready3.inputs.trans (ready2.inputs.trans ready1.inputs)},stub3,keyboard3⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_application_push_keyboard
#print axioms SlispCompiler.Correctness.fullCompile_native_application_push3_saved_keyboard_bios_events
