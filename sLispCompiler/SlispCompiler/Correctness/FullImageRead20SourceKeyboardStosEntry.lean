import SlispCompiler.Correctness.FullImageRead20StosControl
import SlispCompiler.Correctness.FullImageRead20StosResources
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Compiler-backed AA produces one SAME actual control/CPU/source/token/keyboard
endpoint and preserves all low caller words. Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_source_keyboard_stos_entry
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+24))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536) (nonzero : SectorLisp.X86.readByteReg before.bus.machine.arch .al≠0)
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.bus.machine.arch.regs .di).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.getTokenStore before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+25) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch (token++[SectorLisp.X86.readByteReg before.bus.machine.arch .al]) ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.inputs=before.inputs ∧ final.world=final.bus.machine.arch.memory ∧
      final=fullImageRead20StosReturned profiles before ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x96] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,whole,_⟩ := fullCompile_read20_store_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+24-image.layout.codeStart=target-image.layout.codeStart+24 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+24) [0xaa,0x96] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using whole) pre.nativeCode
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xaa := by
    unfold fullImageRetCodeAddress;rw [quiet.cursor,entry,pre.codeSegment]
    exact literal 0 0xaa (by decide)
  let final := fullImageRead20StosReturned profiles before
  have run := fullImage_read20_stos_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.toNativeReady platform pre.direction
  obtain ⟨arch,memory,segments,flags,worldFrame,inputs⟩ := fullImage_read20_stos_returned_frame profiles before
  have actualArch : final.bus.machine.arch=SectorLisp.X86.getTokenStore before.bus.machine.arch := arch
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0xaa] := by
    unfold SectorLisp.X86.fetch;rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    simp only [List.map_cons,List.map_nil,show (BitVec.ofNat 16 0 : Word)=0 by rfl]
    have actual := opcode;unfold fullImageRetCodeAddress at actual;rw [quiet.cursor] at actual
    rw [show before.bus.machine.arch.ip+0=before.bus.machine.arch.ip from BitVec.add_zero _,actual];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (0xaa::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base .stosb),1) := rfl
  rw [show 0xaa::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1=[0xaa]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 by rfl,
    ←fetched,List.take_append_drop] at decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [actualArch];exact ⟨false,by simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩
  have core := SectorLisp.X86.ArchitectureCore.base_step_lift cpu
  have es : before.bus.machine.arch.segments .es=0x7c0 := by rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 32768≤(before.bus.machine.arch.regs .di).toNat := by omega
  have ds := pre.representation.runtime.evaluation.heap.ds
  have tokenPost := SectorLisp.X86.get_token_store_prefix tokenRep destination ds es room nonzero
  have finalPre := pre.read20_stos compiled heapScratch
  have finalKeyboard := keyboard.read20_stos es lower
  have finalStub : FullImageTeletypeStubLoaded (SectorLisp.X86.getTokenStore before.bus.machine.arch) := by
    constructor
    · rw [fullImage_read20_stos_byte_frame es lower _ (Or.inl (by decide))];exact stub.vector0
    · rw [fullImage_read20_stos_byte_frame es lower _ (Or.inl (by decide))];exact stub.vector1
    · rw [fullImage_read20_stos_byte_frame es lower _ (Or.inl (by decide))];exact stub.vector2
    · rw [fullImage_read20_stos_byte_frame es lower _ (Or.inl (by decide))];exact stub.vector3
    · rw [fullImage_read20_stos_byte_frame es lower _ (Or.inr (by decide))];exact stub.stub
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+25) := by
    rw [actualArch];change before.bus.machine.arch.ip+1=_;rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+24) 1
  have bound : target+26≤65536 := by
    have length := congrArg List.length whole;simp at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=decide (target%2=0) := by
    change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=_
    rw [quiet.cursor,entry]
    simpa [Nat.add_mod] using fullImageCode_alignment before.bus.machine (target+24) fixed (by omega)
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x96 := by
    have bytes := (fullImageCode_word_bytes before.bus.machine (target+24) fixed (by omega)).2
    have successor := literal 1 0x96 (by decide)
    rw [←pre.codeSegment] at successor
    have actual : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+24)))=0x96 :=
      bytes.trans (by simpa [Nat.add_assoc] using successor)
    simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,quiet.cursor,entry,fullImageFreshTripleWord] using actual
  have returnedPrefetch : final.bus.machine.prefetch=(fullImageRetFreshConsumed before.bus.machine).prefetch := rfl
  have returnedQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0x96] else []) := by
    rw [returnedPrefetch];simp only [fullImageRetFreshConsumed,aligned]
    by_cases even : target%2=0 <;> simp [even,high]
  have returnedCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25+(if target%2=0 then 1 else 0)) := by
    rw [returnedPrefetch];simp only [fullImageRetFreshConsumed,aligned,quiet.cursor,entry]
    by_cases even : target%2=0
    · simp only [even,decide_true,↓reduceIte];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+24) 2
    · simp only [even,decide_false,Bool.false_eq_true,↓reduceIte];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+24) 1
  refine ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),actualArch,finalIp,?_,?_,?_,flags,inputs,worldFrame.trans memory.symm,
    rfl,returnedQueue,returnedCursor,fullImage_read20_stos_returned_ready profiles before quiet.toNativeReady,?_,?_⟩
  · rw [actualArch];exact finalPre
  · rw [actualArch];exact tokenPost
  · intro offset bound;rw [actualArch];exact fullImage_read20_stos_caller_word compiled pre lower bound
  · rw [actualArch];exact finalStub
  · rw [actualArch];exact finalKeyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_source_keyboard_stos_entry
