import SlispCompiler.Correctness.FullImageInternXorBiosEvents
import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageInternSaveCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Compiler-derived31FF resets DI and retains actual search30 opcode5E.
The actual length cache and full source resources remain unchanged.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_xor_source_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+18))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+18+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternXorArch auxiliary before.bus.machine.arch ∧
      lookupLabel image.labels 30=.ok (target+20) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+20) ∧
      final.bus.machine.arch.regs .di=0 ∧
      (∀ reg,reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x5e]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+20+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,_,_,_,window,searchFound⟩ := fullCompile_nativeInternPreparationCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+17) [0x45,0x31,0xff] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using window) pre.nativeCode
  obtain ⟨search,next,actualSearch,_,searchBase,popWindow,_,_,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
  have searchEq : search=target+20 := by rw [searchFound] at actualSearch;exact (Except.ok.inj actualSearch).symm
  subst search
  have popLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+20) [0x5e] :=
    NativeSourceLiteralLoaded.of_code searchBase popWindow pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte0 := literal 1 0x31 (by decide)
  have byte1 := literal 2 0xff (by decide)
  have byte2 := popLiteral 0 0x5e (by decide)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageInternXorBytes before.bus.machine (target+18) :=
    ⟨by simpa only [show target+17+1=target+18 by omega] using byte0,
      by simpa only [show target+17+2=target+18+1 by omega] using byte1⟩
  have bound : target+21≤65536 := by
    have size := congrArg List.length popWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2≠0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x31] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have nextOffset : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+18)+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using cursor
  have oddQueued : queued=true → (target+18)%2=1 := by
    intro h;have odd : target%2≠0 := of_decide_eq_true h;omega
  let final := fullImageInternXorReturned queued profiles (target+18) auxiliary before
  have run := fullImage_intern_xor_event_step (auxiliary:=auxiliary) queued profiles haltProfile waitProfile bytes fixed (by omega)
    queueInput nextOffset oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_intern_xor_returned_core queued profiles (target+18) auxiliary before bytes entry
  have cpu := fullImage_intern_xor_returned_cpu queued profiles (target+18) auxiliary before bytes entry
  obtain ⟨arch,prefetch,registers,segments,memory,ip,_,_⟩ := fullImage_intern_xor_returned_frame profiles queued (target+18) auxiliary before
  have regs (reg : SectorLisp.X86.Reg) (other : reg≠.di) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [registers];simp [SectorLisp.X86.setReg,other]
  have di : final.bus.machine.arch.regs .di=0 := by rw [registers];simp [SectorLisp.X86.setReg]
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have resources : FullImageExecutionPre image semantic final.bus.machine.arch limit reserve :=
    pre.scratch_readonly compiled memory segments (regs .cx (by decide)) (regs .bp (by decide))
      (regs .sp (by decide)) (regs .bx (by decide)) direction
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : (BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+19))) : Byte)=0x5e :=
    (fullImageCode_word_bytes before.bus.machine (target+19) fixed (by omega)).2.trans
      (by simpa only [show target+19+1=target+20 by omega,Nat.add_zero] using byte2)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x5e]) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have aligned : (target+18)%2=0 := by omega
      simp [fullImageInternXorConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
    · have selected : queued=true := by simp [queued,even]
      simp only [fullImageInternXorConsumed,selected,ite_true,fullImageGcPairConsumed,even,ite_false]
      simpa only [show (target+18)+1=target+19 by omega] using congrArg (fun b : Byte => [b]) high
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+20+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have aligned : (target+18)%2=0 := by omega
      have selected : queued=false := by simp [queued,even]
      simp only [fullImageInternXorConsumed,selected,Bool.false_eq_true,ite_false,aligned,ite_true,fullImageFreshTwoConsumed,even,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+18) 2
    · have selected : queued=true := by simp [queued,even]
      simp only [fullImageInternXorConsumed,selected,ite_true,fullImageGcPairConsumed,even,ite_false]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+19) 2
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),arch,searchFound,
    by rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+18) 2,
    di,regs,memory,segments,direction,resources,tokenPost,words,naturalQueue,naturalCursor,
    fullImage_intern_xor_returned_ready queued profiles (target+18) auxiliary before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_xor_source_events
