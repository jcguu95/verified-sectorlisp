import SlispCompiler.Correctness.FullImageInternScasFrames
import SlispCompiler.Correctness.FullImageInternSkipBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternSearchResources
import SectorLisp.X86.InternScanStep
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual AE reads ES:DI and derives the next JNE condition from that byte.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_scas_fresh_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+29))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29))
    (accumulator : before.bus.machine.arch.regs .ax=0)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageInternScasReturned (false) profiles before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternScasArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+30) ∧ final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+1 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))=0) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x75]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+30+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,_,base,_,scanWindow,_⟩ := fullCompile_nativeInternSkipCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have window : (image.code.drop (target-image.layout.codeStart+29)).take 2=[0xae,0x75] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 2) scanWindow
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+29) [0xae,0x75] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [show target+29-image.layout.codeStart=target-image.layout.codeStart+29 by omega] using window) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0xae (by simp)
  have byte1 := literal 1 0x75 (by simp)
  rw [←cs] at byte0 byte1
  have bound : target+29+2≤65536 := by
    have size := congrArg List.length window
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := false
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0xae] else [] := by simpa [queued] using queue
  have opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xae := by
    intro _;simpa only [fullImageRetCodeAddress,cursor,Nat.add_zero] using byte0
  let final := fullImageInternScasReturned queued profiles before
  have run := fullImage_intern_scas_event_step queued profiles haltProfile waitProfile queueInput opcode platform ready
  obtain ⟨core,cpu⟩ := fullImage_intern_scas_returned_core queued profiles (target+29) before (by simpa only [Nat.add_zero] using byte0) entry
  obtain ⟨arch,prefetch,registers,segments,memory,ip,_,_⟩ := fullImage_intern_scas_returned_frame profiles queued before
  have forward : before.bus.machine.arch.flags.direction=false := pre.projection.direction
  have di : final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+1 := by
    rw [registers];simp [SectorLisp.X86.setReg,StringData.nextIndex,StringData.elementSize,forward]
  have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠.di) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [registers];simp [SectorLisp.X86.setReg,notDi]
  have zero : final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))=0 := by
    rw [arch,fullImage_intern_scas_arch]
    exact SectorLisp.X86.intern_scasb_zero (by simp [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,accumulator])
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have resources := pre.readonly_frame compiled memory segments (regs .bp (by decide)) (regs .sp (by decide)) (regs .bx (by decide)) direction
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have aligned : (PrefetchBus.target before.bus.machine).aligned=decide (target%2≠0) := by
    change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=_
    rw [cursor,fullImageCode_alignment before.bus.machine (target+29) fixed (by omega)]
    by_cases even : target%2=0
    · have parity : (target+29)%2≠0 := by omega
      simp [even,parity]
    · have parity : (target+29)%2=0 := by omega
      simp [even,parity]
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x75 := by
    have h := (fullImageCode_word_bytes before.bus.machine (target+29) fixed bound).2.trans byte1
    simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,cursor,fullImageFreshTripleWord] using h
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x75]) := by
    rw [prefetch];by_cases even : target%2=0 <;> simp [fullImageInternScasConsumed,queued,fullImageRetFreshConsumed,aligned,even,high]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+30+(if target%2=0 then 0 else 1)) := by
    rw [prefetch];by_cases even : target%2=0
    · simp only [fullImageInternScasConsumed,queued,Bool.false_eq_true,ite_false,fullImageRetFreshConsumed,
        aligned,even,cursor]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+29) 1
    · have odd : target%2=1 := by omega
      simp only [fullImageInternScasConsumed,queued,Bool.false_eq_true,ite_false,fullImageRetFreshConsumed,
        aligned,odd,reduceCtorEq,cursor]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+29) 2
  have postIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+30) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+29) 1
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),arch,postIp,di,regs,zero,memory,segments,resources,tokenPost,words,naturalQueue,naturalCursor,
    fullImage_intern_scas_returned_ready queued profiles before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_scas_fresh_source_events
