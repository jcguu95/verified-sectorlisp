import SlispCompiler.Correctness.FullImageGetTokenDelimiterCompare
import SlispCompiler.Correctness.FullImageNativeCmpDlCacheViewEvents
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual compiler post-echo CMP DL41, original BP resource view and true RAM
queue/cursor in both alignments. aided by Muse Spark and Codex. -/
theorem fullCompile_read21_look_paren_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+29))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeGetTokenLookParenCompared before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+32) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=
        decide (41<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+29)%2=0 then [0x77] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+32+(if (target+29)%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,_,base,_,whole⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+29-image.layout.codeStart=target-image.layout.codeStart+29 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+29)
      ([0x80,0xfa,0x29,0x77,3,0xe9,3,0,0xe9]++relativeBytes next (target+40)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using whole) pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte0 := literal 0 0x80 (by simp)
  have byte1 := literal 1 0xfa (by simp)
  have byte2 := literal 2 0x29 (by simp)
  have byte3 := literal 3 0x77 (by simp)
  rw [←cs] at byte0 byte1 byte2 byte3
  have bytes : FullImageNativeCmpDlBytes before.bus.machine (target+29) 41 :=
    ⟨by simpa only [Nat.add_zero] using byte0,by simpa only [Nat.add_assoc] using byte1,
      by simpa only [Nat.add_assoc] using byte2⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bound := fullCompile_getToken_delimiter_bound compiled found
  obtain ⟨final,event,run,core,arch,resources,prefetch,words,ready⟩ :=
    fullImage_native_cmp_dl_cache_view_events false profiles haltProfile waitProfile pre bytes fixed (by omega) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have canonical : final.bus.machine.arch=nativeGetTokenLookParenCompared before.bus.machine.arch := arch
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [canonical];exact ⟨rfl,rfl,rfl⟩
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    exact fullImage_literal_three_runtime_step (b0:=0x80) (b1:=0xfa) (b2:=0x29) (by omega)
      (by simpa [relative,List.take_take] using congrArg (List.take 3) whole)
      pre.nativeCode cs entry (by decide) (by decide) (by decide) (by intro tail;rfl)
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+32) := by
    rw [canonical];change before.bus.machine.arch.ip+3=_;rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+29) 3
  have below : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=
      decide (41<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat) := by
    rw [canonical]
    change SectorLisp.X86.conditionHolds (SectorLisp.X86.byteAluFlags .cmp
      (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) 41 before.bus.machine.arch.flags) .above=_
    exact SectorLisp.X86.token_byte_cmp_above _ _ _
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+31)))=0x77 :=
    ((fullImageCode_word_bytes before.bus.machine (target+31) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc] using byte3))
  have advance : (BitVec.ofNat 16 (target+29) : Word)+2=BitVec.ofNat 16 (target+31) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+29) 2
  have queue : final.bus.machine.prefetch.bytes=(if (target+29)%2=0 then [0x77] else []) := by
    rw [prefetch]
    by_cases even : (target+29)%2=0
    · simp only [fullImageNativeCmpDlConsumed,Bool.false_eq_true,↓reduceIte,even]
      change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine ((BitVec.ofNat 16 (target+29) : Word)+2))]=[0x77]
      rw [advance,high]
    · simp only [fullImageNativeCmpDlConsumed,Bool.false_eq_true,↓reduceIte,even]
      rfl
  have cursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+32+(if (target+29)%2=0 then 1 else 0)) := by
    rw [prefetch]
    by_cases even : (target+29)%2=0
    · simp only [fullImageNativeCmpDlConsumed,Bool.false_eq_true,↓reduceIte,even]
      change (BitVec.ofNat 16 (target+29) : Word)+2+2=_
      simp [BitVec.ofNat_add_ofNat,Nat.add_assoc]
    · simp only [fullImageNativeCmpDlConsumed,Bool.false_eq_true,↓reduceIte,even,Nat.add_zero]
      change (BitVec.ofNat 16 (target+29) : Word)+1+2=_
      simp [BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have finalToken : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [frame.2.1,frame.2.2];exact tokenRep.bytes i inside
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),canonical,ip,below,
    frame.1,frame.2.1,frame.2.2,resources,finalToken,words,queue,cursor,ready,keyboard.memory_frame frame.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_look_paren_cache_view_events
