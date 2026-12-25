import SlispCompiler.Correctness.FullImageInternAppendAddCpu
import SlispCompiler.Correctness.FullImageInternAppendArithmetic
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternAppendResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual01 C8 adds AX/CX with source room proving no carry and natural72 prefetch.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_add_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+3))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (left : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 semantic.finish)
    (count : before.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1))
    (room : semantic.finish+token.length+1≤image.layout.symbolLimit)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0x01] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+3+(if target%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageInternAppendAddReturned (decide (target%2=0)) profiles (target+3) false before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageInternAppendAddArch false before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+5) ∧ final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (semantic.finish+token.length+1) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .below=false ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier atom limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x72] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+5+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,_,_,addWindow,_,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have pair : (image.code.drop (target-image.layout.codeStart+3)).take 2=[0x01,0xc8] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 2) addWindow
  have one : (image.code.drop (target-image.layout.codeStart+5)).take 1=[0x72] := by
    simpa [List.drop_take,List.drop_drop,List.take_take,List.map_append,Nat.add_assoc] using congrArg (fun bytes => (bytes.drop 2).take 1) addWindow
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+3) [0x01,0xc8] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using pair) pre.projection.nativeCode
  have literalAe : NativeSourceLiteralLoaded image before.bus.machine.arch (target+5) [0x72] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using one) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0x01 (by simp)
  have byte1 := literal 1 0xc8 (by simp)
  have byteAe := literalAe 0 0x72 (by simp)
  rw [←cs] at byte0 byte1 byteAe
  have bytes : FullImageInternAppendAddBytes before.bus.machine (target+3) := ⟨by simpa only [Nat.add_zero] using byte0,byte1⟩
  have bound : target+5+1≤65536 := by
    have size := congrArg List.length one
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2=0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x01] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have cursorInput : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+3+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using cursor
  have oddQueued : queued=true → (target+3)%2=1 := by
    intro h;have even : target%2=0 := of_decide_eq_true h;omega
  let final := fullImageInternAppendAddReturned queued profiles (target+3) false before
  have run := fullImage_intern_append_add_event_step queued (auxiliary:=false) profiles haltProfile waitProfile bytes fixed (by omega) queueInput cursorInput oddQueued ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_intern_append_add_returned_core queued profiles (target+3) false before bytes entry
  have cpu := fullImage_intern_append_add_returned_cpu queued profiles (target+3) false before bytes entry
  obtain ⟨arch,prefetch,registers,segments,memory,ip,_,_⟩ := fullImage_intern_append_add_returned_frame profiles queued (target+3) false before
  have ax : final.bus.machine.arch.regs .ax=BitVec.ofNat 16 (semantic.finish+token.length+1) := by
    rw [registers];simp only [SectorLisp.X86.setReg,ite_true,left,count]
    simpa only [Nat.add_assoc] using BitVec.ofNat_add_ofNat semantic.finish (token.length+1)
  have noCarry : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .below=false := by
    rw [arch]
    change SectorLisp.X86.conditionHolds (Arithmetic.aluFlags .word .add (before.bus.machine.arch.regs .ax) (before.bus.machine.arch.regs .cx) before.bus.machine.arch.flags false) .below=false
    rw [fullImageGc_add_word_flags,left,count]
    exact (intern_append_add_no_carry semantic.finish (token.length+1) image.layout.symbolLimit before.bus.machine.arch.flags (by simpa only [Nat.add_assoc] using room) (fullCompile_symbol_limit compiled)).2
  have regs (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [registers];simp [SectorLisp.X86.setReg,notAx]
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have resources := pre.readonly_frame compiled memory segments (regs .bp (by decide)) (regs .sp (by decide)) (regs .bx (by decide)) direction
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+3+1)))=0x72 :=
    (fullImageCode_word_bytes before.bus.machine (target+3+1) fixed (by omega)).2.trans (by simpa [Nat.add_assoc] using byteAe)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0x72] else []) := by
    rw [prefetch];by_cases even : target%2=0
    · simp [fullImageInternAppendAddConsumed,queued,even,fullImageGcPairConsumed,high]
    · have aligned : (target+3)%2=0 := by omega
      simp [fullImageInternAppendAddConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+5+(if target%2=0 then 1 else 0)) := by
    rw [prefetch];by_cases even : target%2=0
    · simp only [fullImageInternAppendAddConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+3+1) 2
    · have aligned : (target+3)%2=0 := by omega
      simp only [fullImageInternAppendAddConsumed,queued,even,decide_false,Bool.false_eq_true,ite_false,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+3) 2
  have postIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+5) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+3) 2
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),arch,postIp,ax,noCarry,regs,memory,segments,resources,tokenPost,words,naturalQueue,naturalCursor,
    fullImage_intern_append_add_returned_ready queued profiles (target+3) false before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_add_source_events
