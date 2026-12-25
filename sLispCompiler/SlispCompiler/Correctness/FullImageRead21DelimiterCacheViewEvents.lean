import SlispCompiler.Correctness.FullImageGetTokenDelimiterCompare
import SlispCompiler.Correctness.FullImageCmpBranchCacheViewEvents
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual compiler post-echo CMP AL41, original BP resource view and true RAM
queue/cursor in both alignments. aided by Muse Spark and Codex. -/
theorem fullCompile_read21_delimiter_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+19))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeGetTokenDelimiterCompared before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+21) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=
        decide ((SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤41) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+19)%2=0 then [] else [0x76]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+21+(if (target+19)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,_,base,whole,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+19-image.layout.codeStart=target-image.layout.codeStart+19 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+19)
      ([0x3c,0x29,0x76,3,0xe9,3,0,0xe9]++relativeBytes (target+40) (target+29)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using whole) pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte0 := literal 0 0x3c (by simp)
  have byte1 := literal 1 0x29 (by simp)
  have byte2 := literal 2 0x76 (by simp)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageCmpAlBytes 41 before.bus.machine (target+19) :=
    ⟨by simpa only [Nat.add_zero] using byte0,by simpa only [Nat.add_assoc] using byte1⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bound := fullCompile_getToken_delimiter_bound compiled found
  obtain ⟨final,event,run,core,arch,resources,prefetch,words,ready⟩ :=
    fullImage_cmp_al_cache_view_events false profiles haltProfile waitProfile pre bytes fixed (by omega) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have canonical : final.bus.machine.arch=nativeGetTokenDelimiterCompared before.bus.machine.arch := arch
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [canonical];exact ⟨rfl,rfl,rfl⟩
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    exact fullImage_literal_two_runtime_step (b0:=0x3c) (b1:=0x29) (by omega)
      (by simpa [relative,List.take_take] using congrArg (List.take 2) whole)
      pre.nativeCode cs entry (by decide) (by decide) (by intro tail;rfl)
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+21) := by
    rw [canonical];change before.bus.machine.arch.ip+2=_;rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+19) 2
  have below : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=
      decide ((SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤41) := by
    rw [canonical]
    change SectorLisp.X86.conditionHolds (SectorLisp.X86.byteAluFlags .cmp
      (SectorLisp.X86.readByteReg before.bus.machine.arch .al) 41 before.bus.machine.arch.flags) .belowOrEqual=_
    exact SectorLisp.X86.token_byte_cmp_below _ _ _
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+20)))=0x76 :=
    ((fullImageCode_word_bytes before.bus.machine (target+20) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc] using byte2))
  have cursorStep : (BitVec.ofNat 16 (target+19) : Word)+1=BitVec.ofNat 16 (target+20) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+19) 1
  have queue : final.bus.machine.prefetch.bytes=(if (target+19)%2=0 then [] else [0x76]) := by
    rw [prefetch]
    by_cases even : (target+19)%2=0
    · simp only [fullImageCmpAlConsumed,Bool.false_eq_true,↓reduceIte,even]
      rfl
    · simp only [fullImageCmpAlConsumed,Bool.false_eq_true,↓reduceIte,even]
      unfold fullImageFreshOddPairConsumed
      rw [cursorStep]
      change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+20)))]=[0x76]
      exact congrArg (fun byte : Byte => [byte]) high
  have cursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+21+(if (target+19)%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : (target+19)%2=0
    · simp only [fullImageCmpAlConsumed,Bool.false_eq_true,↓reduceIte,even,Nat.add_zero]
      change (BitVec.ofNat 16 (target+19) : Word)+2=BitVec.ofNat 16 (target+21)
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+19) 2
    · simp only [fullImageCmpAlConsumed,Bool.false_eq_true,↓reduceIte,even]
      unfold fullImageFreshOddPairConsumed
      rw [cursorStep]
      change (BitVec.ofNat 16 (target+20) : Word)+2=BitVec.ofNat 16 (target+21+1)
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+20) 2
  have finalToken : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [frame.2.1,frame.2.2];exact tokenRep.bytes i inside
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),canonical,ip,below,
    frame.1,frame.2.1,frame.2.2,resources,finalToken,words,queue,cursor,ready,keyboard.memory_frame frame.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_delimiter_cache_view_events
