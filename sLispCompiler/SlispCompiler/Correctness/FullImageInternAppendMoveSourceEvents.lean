import SlispCompiler.Correctness.FullImageInternCandidateMoveCore
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternAppendBytes
import SlispCompiler.Correctness.FullImageInternAppendResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual append32 MOV AX,DI retains both saved stack words and the source resource
contract and the natural prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_move_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier atom keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before.bus.machine.arch frontier atom limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+1))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0x89] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1+(if target%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageInternCandidateMoveReturned .candidate profiles (decide (target%2=0)) (target+1) before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternCandidateMoveArch .candidate before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+1+2) ∧
      final.bus.machine.arch.regs (.ax : SectorLisp.X86.Reg)=before.bus.machine.arch.regs (.di : SectorLisp.X86.Reg) ∧
      (∀ reg,reg≠(.ax : SectorLisp.X86.Reg) → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier atom limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [(0x01 : Byte)] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1+2+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,_,moveWindow,addWindow,_,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have nextWindow : (image.code.drop (target-image.layout.codeStart+1+2)).take 1=[(0x01 : Byte)] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 1) addWindow
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+1) [0x89,(0xf8 : Byte).toNat] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using moveWindow) pre.projection.nativeCode
  have nextLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+1+2) [(0x01 : Byte).toNat] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [Nat.add_assoc,relative] using nextWindow) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0x89 (by simp)
  have byte1 := literal 1 (0xf8 : Byte) (by simp)
  have byte2 := nextLiteral 0 (0x01 : Byte) (by simp)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageInternCandidateMoveBytes .candidate before.bus.machine (target+1) :=
    ⟨by simpa only [Nat.add_zero] using byte0,byte1⟩
  have bound : target+1+3≤65536 := by
    have size := congrArg List.length nextWindow
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2=0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x89] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have nextOffset : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+1)+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using cursor
  have oddQueued : queued=true → (target+1)%2=1 := by
    intro h;have even : target%2=0 := of_decide_eq_true h;omega
  let final := fullImageInternCandidateMoveReturned .candidate profiles queued (target+1) before
  have run := fullImage_intern_candidate_move_event_step .candidate profiles haltProfile waitProfile queued bytes fixed (by omega)
    queueInput nextOffset oddQueued platform ready
  obtain ⟨core,cpu⟩ := fullImage_intern_candidate_move_returned_core .candidate profiles queued (target+1) before bytes entry
  obtain ⟨arch,prefetch,segments,memory,flags,ip,moved,regs,_,_⟩ := fullImage_intern_candidate_move_returned_frame .candidate profiles queued (target+1) before
  have notBp : (.bp : SectorLisp.X86.Reg)≠(.ax : SectorLisp.X86.Reg) := by decide
  have notSp : (.sp : SectorLisp.X86.Reg)≠(.ax : SectorLisp.X86.Reg) := by decide
  have notBx : (.bx : SectorLisp.X86.Reg)≠(.ax : SectorLisp.X86.Reg) := by decide
  have resources := pre.readonly_frame compiled memory segments (regs .bp notBp) (regs .sp notSp) (regs .bx notBx)
    (congrArg (fun f => f.direction) flags)
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+1+1)))=(0x01 : Byte) :=
    (fullImageCode_word_bytes before.bus.machine (target+1+1) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc,Nat.add_zero] using byte2)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0x01] else []) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp [fullImageInternMovConsumed,queued,even,fullImageGcPairConsumed,high]
    · have aligned : (target+1)%2=0 := by omega
      simp [fullImageInternMovConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1+2+(if target%2=0 then 1 else 0)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp only [fullImageInternMovConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+1+1) 2
    · have aligned : (target+1)%2=0 := by omega
      simp only [fullImageInternMovConsumed,queued,even,decide_false,Bool.false_eq_true,ite_false,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+1) 2
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),arch,
    by rw [ip,entry];exact BitVec.ofNat_add_ofNat (target+1) 2,moved,regs,memory,segments,flags,resources,tokenPost,words,
    naturalQueue,naturalCursor,fullImage_intern_candidate_move_returned_ready .candidate profiles queued (target+1) before ready,
    keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_move_source_events
