import SlispCompiler.Correctness.FullImageRead21KeyboardProvenance
import SlispCompiler.Correctness.FullImageXorAxBiosEvents
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardXchg
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- General keyboard XOR accepts the fresh odd entry left by a whitespace jump.
The existing instruction event proof handles all fetch cases; AF remains independent.
Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_xor_natural_source_events
    (queued auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 21=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageXorAxArch auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+2) ∧
      final.bus.machine.arch.regs .ax=0 ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.prefetch=(fullImageXorAxConsumed queued before.bus.machine site).prefetch ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [] else [0xcd]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+2+(if site%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,echo,actualFound,_,base,whole⟩ := fullCompile_read21_keyboard_bytes compiled
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch site
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++ relativeBytes echo (site+9)) :=
    NativeSourceLiteralLoaded.of_code base whole pre.nativeCode
  have byte0 := literal 0 0x31 (by simp)
  have byte1 := literal 1 0xc0 (by simp)
  rw [←pre.codeSegment] at byte0 byte1
  have bytes : FullImageXorAxBytes before.bus.machine site := ⟨by simpa using byte0,byte1⟩
  have bound : site+9≤65536 := by
    have length := congrArg List.length whole
    simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let final := fullImageXorAxReturned queued profiles site auxiliary before
  have run := fullImage_xor_ax_event_step (auxiliary := auxiliary) queued profiles haltProfile waitProfile bytes fixed (by omega)
    queue cursor oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have cpu := fullImage_xor_ax_returned_cpu queued profiles site auxiliary before bytes entry
  have core := fullImage_xor_ax_returned_core queued profiles site auxiliary before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,_,_⟩ := fullImage_xor_ax_returned_frame profiles queued site auxiliary before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.scratch_readonly compiled memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) direction
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+2) := by rw [ip,entry];exact BitVec.ofNat_add_ofNat site 2
  have ax : final.bus.machine.arch.regs .ax=0 := by rw [regs];simp [SectorLisp.X86.setReg]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (site+1)))=0xcd := by
    have read := (fullImageCode_word_bytes before.bus.machine (site+1) fixed (by omega)).2
    have nextByte := literal 2 0xcd (by simp)
    rw [←pre.codeSegment] at nextByte
    exact read.trans (by simpa [Nat.add_assoc] using nextByte)
  have cursorOne : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have naturalQueue : final.bus.machine.prefetch.bytes=(if site%2=0 then [] else [0xcd]) := by
    rw [prefetch]
    by_cases even : site%2=0
    · have no : queued=false := by cases h : queued <;> simp_all
      simp [fullImageXorAxConsumed,no,even,fullImageFreshTwoConsumed]
    · have odd : site%2=1 := by have h := Nat.mod_lt site (by decide : 0<2);omega
      cases queued
      · simp only [fullImageXorAxConsumed,Bool.false_eq_true,ite_false,even,fullImageFreshOddPairConsumed]
        rw [cursorOne]
        simp [fullImageGcPairConsumed,high]
      · simp [fullImageXorAxConsumed,fullImageGcPairConsumed,high,even]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+2+(if site%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : site%2=0
    · have no : queued=false := by cases h : queued <;> simp_all
      simp only [fullImageXorAxConsumed,no,Bool.false_eq_true,↓reduceIte,even,fullImageFreshTwoConsumed]
      simpa [even] using BitVec.ofNat_add_ofNat site 2
    · have odd : site%2=1 := by have h := Nat.mod_lt site (by decide : 0<2);omega
      cases queued
      · simp only [fullImageXorAxConsumed,Bool.false_eq_true,ite_false,even,fullImageFreshOddPairConsumed]
        rw [cursorOne]
        simp only [fullImageGcPairConsumed]
        simpa [even,Nat.add_assoc] using BitVec.ofNat_add_ofNat (site+1) 2
      · simp only [fullImageXorAxConsumed,ite_true,fullImageGcPairConsumed]
        simpa [even,Nat.add_assoc] using BitVec.ofNat_add_ofNat (site+1) 2
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),arch,finalIp,ax,common,tokenPost,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],memory,segments,prefetch,naturalQueue,naturalCursor,
    fullImage_xor_ax_returned_ready queued profiles site auxiliary before ready,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_xor_natural_source_events
