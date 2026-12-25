import SlispCompiler.Correctness.FullImageInternSubBiosEvents
import SlispCompiler.Correctness.FullImageInternSaveCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Compiler-derived29CD consumes the actual MOV queue and retains45.
The executed BP becomes BP-CX; the original cache VIEW remains explicit.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_sub_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+15))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0x29] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+15+(if target%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternSubArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+17) ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp-before.bus.machine.arch.regs .cx ∧
      (∀ reg,reg≠.bp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x45] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+17+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,_,_,moveWindow,subWindow,_⟩ := fullCompile_nativeInternPreparationCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+15) [0x29,0xcd] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using moveWindow) pre.nativeCode
  have subLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+17) [0x45,0x31,0xff] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using subWindow) pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte0 := literal 0 0x29 (by decide)
  have byte1 := literal 1 0xcd (by decide)
  have byte2 := subLiteral 0 0x45 (by decide)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageInternSubBytes before.bus.machine (target+15) :=
    ⟨by simpa only [Nat.add_zero] using byte0,by simpa only [Nat.add_assoc] using byte1⟩
  have bound : target+20≤65536 := by
    have size := congrArg List.length subWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2=0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x29] else [] := by
    simpa only [queued,decide_eq_true_eq] using queue
  have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+15)+(if queued then 1 else 0)) := by
    simpa only [queued,decide_eq_true_eq] using cursor
  have oddQueued : queued=true → (target+15)%2=1 := by
    intro h;have even : target%2=0 := of_decide_eq_true h;omega
  let final := fullImageInternSubReturned queued profiles (target+15) before
  have run := fullImage_intern_sub_event_step queued profiles haltProfile waitProfile bytes fixed (by omega)
    queueInput next oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_intern_sub_returned_core queued profiles (target+15) before bytes entry
  have cpu := fullImage_intern_sub_returned_cpu queued profiles (target+15) before bytes entry
  obtain ⟨arch,prefetch,registers,segments,memory,ip,_,_⟩ := fullImage_intern_sub_returned_frame profiles queued (target+15) before
  have regs (reg : SectorLisp.X86.Reg) (other : reg≠.bp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [registers];simp [SectorLisp.X86.setReg,other]
  have bp : final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp-before.bus.machine.arch.regs .cx := by rw [registers];rfl
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have resources : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve :=
    pre.scratch_readonly compiled memory segments
      (by simpa [SectorLisp.X86.setReg] using regs .cx (by decide))
      (by simp [SectorLisp.X86.setReg])
      (by simpa [SectorLisp.X86.setReg] using regs .sp (by decide))
      (by simpa [SectorLisp.X86.setReg] using regs .bx (by decide))
      (by change final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction;exact direction)
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : (BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+16))) : Byte)=0x45 :=
    (fullImageCode_word_bytes before.bus.machine (target+16) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc,Nat.add_zero] using byte2)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0x45] else []) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have odd : (target+15)%2=1 := by omega
      simp only [fullImageInternSubConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      simpa only [show (target+15)+1=target+16 by omega] using congrArg (fun b : Byte => [b]) high
    · have aligned : (target+15)%2=0 := by omega
      simp [fullImageInternSubConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+17+(if target%2=0 then 1 else 0)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp only [fullImageInternSubConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+16) 2
    · have aligned : (target+15)%2=0 := by omega
      simp only [fullImageInternSubConsumed,queued,even,decide_false,ite_false,aligned,Bool.false_eq_true,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+15) 2
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),arch,
    by rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+15) 2,
    bp,regs,memory,segments,direction,resources,tokenPost,words,naturalQueue,naturalCursor,
    fullImage_intern_sub_returned_ready queued profiles (target+15) before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_sub_cache_view_events
