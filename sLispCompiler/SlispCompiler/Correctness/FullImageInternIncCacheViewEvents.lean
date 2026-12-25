import SlispCompiler.Correctness.FullImageInternIncFrames
import SlispCompiler.Correctness.FullImageInternSaveCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Compiler-derived45 consumes the actual SUB queue or fresh RAM refill.
The executed BP increases by one with carry retained; the original cache VIEW remains explicit.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_inc_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+17))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0x45] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+17+(if target%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternIncArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+18) ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp+1 ∧
      (∀ reg,reg≠.bp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+18+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,_,_,_,window,_⟩ := fullCompile_nativeInternPreparationCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+17) [0x45,0x31,0xff] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using window) pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte0 := literal 0 0x45 (by decide)
  have byte1 := literal 1 0x31 (by decide)
  rw [←cs] at byte0 byte1
  have bound : target+20≤65536 := by
    have size := congrArg List.length window
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2=0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x45] else [] := by
    simpa only [queued,decide_eq_true_eq] using queue
  have opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x45 := by
    intro h
    have odd : target%2≠0 := by simpa only [queued,decide_eq_false_iff_not] using h
    rw [fullImageRetCodeAddress,cursor]
    simpa only [odd,ite_false,Nat.add_zero] using byte0
  let final := fullImageInternIncReturned queued profiles before
  have run := fullImage_intern_inc_event_step queued profiles haltProfile waitProfile queueInput opcode ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  obtain ⟨core,cpu⟩ := fullImage_intern_inc_returned_core queued profiles (target+17) before
    (by simpa only [Nat.add_zero] using byte0) entry
  obtain ⟨arch,prefetch,registers,segments,memory,ip,_,_⟩ := fullImage_intern_inc_returned_frame profiles queued before
  have regs (reg : SectorLisp.X86.Reg) (other : reg≠.bp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [registers];simp [SectorLisp.X86.setReg,other]
  have bp : final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp+1 := by
    rw [registers];change Arithmetic.unaryResult .word .inc (before.bus.machine.arch.regs .bp)=_
    exact fullImage_intern_inc_result _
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
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp [fullImageInternIncConsumed,queued,even,Prefetch.consume]
    · have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+17) := by simpa only [even,ite_false,Nat.add_zero] using cursor
      have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((target+17)+1)))=0x31 := by simpa only [Nat.add_assoc] using byte1
      have q := fullImage_native_fresh_single_queue before.bus.machine (target+17) 0x31 fixed (by omega) next following
      have aligned : (target+17)%2=0 := by omega
      simpa only [fullImageInternIncConsumed,queued,even,decide_false,Bool.false_eq_true,ite_false,aligned,ite_true] using q.1
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+18+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simpa [fullImageInternIncConsumed,queued,even,Prefetch.consume,Nat.add_assoc] using cursor
    · have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+17) := by simpa only [even,ite_false,Nat.add_zero] using cursor
      have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((target+17)+1)))=0x31 := by simpa only [Nat.add_assoc] using byte1
      have q := fullImage_native_fresh_single_queue before.bus.machine (target+17) 0x31 fixed (by omega) next following
      have aligned : (target+17)%2=0 := by omega
      simpa [fullImageInternIncConsumed,queued,even,aligned,Nat.add_assoc] using q.2
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),arch,
    by rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+17) 1,
    bp,regs,memory,segments,direction,resources,tokenPost,words,naturalQueue,naturalCursor,
    fullImage_intern_inc_returned_ready queued profiles before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_inc_cache_view_events
