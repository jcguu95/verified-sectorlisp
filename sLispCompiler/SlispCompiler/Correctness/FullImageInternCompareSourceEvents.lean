import SlispCompiler.Correctness.FullImageInternCompareCore
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageInternSearchResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual candidate count/candidate moves retain the saved-frontier resource
contract and the natural prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_compare_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+6))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x38]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageInternCompareReturned profiles (decide (target%2≠0)) (target+6) before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternCompareArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+6+2) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction ∧
      (final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di))=0) ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [(0x74 : Byte)]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+2+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,base,_,_,_,_,compareWindow⟩ := fullCompile_nativeInternCandidateCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have threeWindow : (image.code.drop (target-image.layout.codeStart+6)).take 3=[0x38,0x3d,0x74] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 3) compareWindow
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+6) [0x38,0x3d,0x74] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using threeWindow) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0x38 (by simp)
  have byte1 := literal 1 0x3d (by simp)
  have byte2 := literal 2 0x74 (by simp)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageInternCompareBytes before.bus.machine (target+6) :=
    ⟨by simpa only [Nat.add_zero] using byte0,byte1⟩
  have bound : target+6+3≤65536 := by
    have size := congrArg List.length threeWindow
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2≠0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x38] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have nextOffset : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+6)+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using cursor
  have parity : (target+6)%2=target%2 := by simp [Nat.add_mod]
  have oddQueued : queued=true → (target+6)%2=1 := by
    intro h;have odd : target%2≠0 := of_decide_eq_true h;omega
  let final := fullImageInternCompareReturned profiles queued (target+6) before
  have run := fullImage_intern_compare_event_step profiles haltProfile waitProfile queued bytes fixed (by omega)
    queueInput nextOffset oddQueued platform ready
  obtain ⟨core,cpu⟩ := fullImage_intern_compare_returned_core profiles queued (target+6) before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,_,_⟩ := fullImage_intern_compare_returned_frame profiles queued (target+6) before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := rfl
  have resources := pre.readonly_frame compiled memory segments (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) direction
  have bh : SectorLisp.X86.readByteReg before.bus.machine.arch .bh=0 := by
    have bx : before.bus.machine.arch.regs .bx=2 := pre.projection.bx
    simp [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,bx]
  have zero : final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di))=0 := by
    change (Arithmetic.aluFlags .byte .cmp (fullImageInternCompareValue before.bus.machine.arch)
      (SectorLisp.X86.readByteReg before.bus.machine.arch .bh) before.bus.machine.arch.flags false).zero=true ↔ _
    rw [fullImage_cmp_byte_flags]
    simp [SectorLisp.X86.byteAluFlags,SectorLisp.X86.byteAluResult,bh,beq_iff_eq,fullImageInternCompareValue,fullImageInternCompareAddress]
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+6+1)))=(0x74 : Byte) :=
    (fullImageCode_word_bytes before.bus.machine (target+6+1) fixed (by omega)).2.trans
      (by simpa using byte2)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [(0x74 : Byte)]) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have aligned : (target+6)%2=0 := parity.trans even
      simp [fullImageInternCompareConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
    · have selected : queued=true := by simp [queued,even]
      simp only [fullImageInternCompareConsumed,selected,ite_true,fullImageGcPairConsumed,even,ite_false]
      exact congrArg (fun b : Byte => [b]) high
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+2+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have aligned : (target+6)%2=0 := parity.trans even
      simp only [fullImageInternCompareConsumed,queued,even,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      exact BitVec.ofNat_add_ofNat (target+6) 2
    · have selected : queued=true := by simp [queued,even]
      simp only [fullImageInternCompareConsumed,selected,ite_true,fullImageGcPairConsumed,even,ite_false]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+6+1) 2
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),arch,
    by rw [ip,entry];exact BitVec.ofNat_add_ofNat (target+6) 2,regs,memory,segments,direction,zero,resources,tokenPost,words,
    naturalQueue,naturalCursor,fullImage_intern_compare_returned_ready queued profiles (target+6) before ready,
    keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_compare_source_events
