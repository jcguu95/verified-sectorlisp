import SlispCompiler.Correctness.FullImageRead21KeyboardProvenance
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardStosEntry
import SlispCompiler.Correctness.FullImageRead20XchgRuntime
import SlispCompiler.Correctness.FullImageRead20StoreProvenance
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual AX/SI exchange at20+25 reaches original21 with SAME source/token/control.
The actual prefetch remains visible. Aided by Muse Spark and Codex. -/
theorem fullCompile_read21_source_keyboard_entry
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+25))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x96] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25+(if queued then 1 else 0)))
    (alignment : queued=decide (target%2=0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      lookupLabel image.labels 21=.ok (target+26) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageRead20XchgArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.prefetch=(fullImageRead20XchgConsumed queued before.bus.machine).prefetch ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,whole,nextFound⟩ := fullCompile_read20_store_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+24-image.layout.codeStart=target-image.layout.codeStart+24 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+24) [0xaa,0x96] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using whole) pre.nativeCode
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x96 := by
    rw [entry,pre.codeSegment];simpa [Nat.add_assoc] using literal 1 0x96 (by decide)
  have opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x96 := by
    intro fresh;unfold fullImageRetCodeAddress;rw [cursor];simpa [fresh,entry] using byte
  let final := fullImageRead20XchgReturned queued profiles before
  have run := fullImage_read20_xchg_event_step queued profiles haltProfile waitProfile queue opcode ready platform
  obtain ⟨arch,prefetch,memory,segments,flags,_,_⟩ := fullImage_read20_xchg_returned_frame queued profiles before
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=150::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _=_
    rw [show before.bus.machine.arch.ip+0=before.bus.machine.arch.ip from BitVec.add_zero _,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.core (.xchgReg .ax .si))),1) := by rw [fetched];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact ⟨false,by simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩
  have core := SectorLisp.X86.ArchitectureCore.base_step_lift cpu
  have common := pre.scratch_readonly compiled memory segments (by rw [arch];rfl) (by rw [arch];rfl)
    (by rw [arch];rfl) (by rw [arch];rfl) (congrArg (fun f => f.direction) flags)
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i bound;rw [memory,segments];exact tokenRep.bytes i bound
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) := by
    rw [arch];change before.bus.machine.arch.ip+1=_;rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+25) 1
  obtain ⟨site,echo,siteFound,_,siteBase,siteWindow⟩ := fullCompile_read21_keyboard_bytes compiled
  have siteEq : site=target+26 := by rw [nextFound] at siteFound;exact (Except.ok.inj siteFound).symm
  subst site
  have literal21 : NativeSourceLiteralLoaded image before.bus.machine.arch (target+26)
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++ relativeBytes echo (target+26+9)) :=
    NativeSourceLiteralLoaded.of_code siteBase siteWindow pre.nativeCode
  have bound : target+35≤65536 := by
    have length := congrArg List.length siteWindow
    simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have freshCursor : queued=false → before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25) := by
    intro fresh;simpa [fresh] using cursor
  have aligned : queued=false → (PrefetchBus.target before.bus.machine).aligned=true := by
    intro fresh
    change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=true
    rw [freshCursor fresh]
    rw [fullImageCode_alignment before.bus.machine (target+25) fixed (by omega)]
    have odd : target%2≠0 := by intro even;simp [even,fresh] at alignment
    have modBound := Nat.mod_lt target (by decide : 0<2)
    have remainder : target%2=1 := by omega
    simp [Nat.add_mod,remainder]
  have high : queued=false → BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x31 := by
    intro fresh
    have bytes := (fullImageCode_word_bytes before.bus.machine (target+25) fixed (by omega)).2
    have successor := literal21 0 0x31 (by simp)
    rw [←pre.codeSegment] at successor
    have actual : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+25)))=0x31 :=
      bytes.trans (by simpa [Nat.add_assoc] using successor)
    simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,freshCursor fresh,fullImageFreshTripleWord] using actual
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have yes : queued=true := by simpa [even] using alignment
      simp [fullImageRead20XchgConsumed,yes,Prefetch.consume,even]
    · have no : queued=false := by simpa [even] using alignment
      simp [fullImageRead20XchgConsumed,no,fullImageRetFreshConsumed,aligned no,high no,even]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have yes : queued=true := by simpa [even] using alignment
      simp [fullImageRead20XchgConsumed,yes,Prefetch.consume,cursor,even]
    · have no : queued=false := by simpa [even] using alignment
      simp only [fullImageRead20XchgConsumed,no,Bool.false_eq_true,↓reduceIte,fullImageRetFreshConsumed,aligned no,freshCursor no]
      simpa [even,Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+25) 2
  exact ⟨final,_,nextFound,run,cpu,core,.cpu cpu (.zero _ world),arch,finalIp,common,tokenPost,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],memory,segments,flags,prefetch,
    naturalQueue,naturalCursor,fullImage_read20_xchg_returned_ready queued profiles before ready,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_entry
