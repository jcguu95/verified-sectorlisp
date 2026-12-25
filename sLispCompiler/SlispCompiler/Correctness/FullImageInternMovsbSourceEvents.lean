import SlispCompiler.Correctness.FullImageInternMovsbReturnedReady
import SlispCompiler.Correctness.FullImageInternCopyExecution
import SlispCompiler.Correctness.FullImageInternReturnBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Source F3A4 constructs the actual copy and ordered namespace extension.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_movsb_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+25))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (nonempty : token≠[])
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 semantic.finish)
    (count : before.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1))
    (order : semantic.finish≤scratch) (sourceEnd : scratch+token.length+1<65536)
    (within : semantic.finish+token.length+1≤limit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0xf3] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if target%2=0 then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.internCopy before.bus.machine.arch ∧
      lookupLabel image.labels 33=.ok (target+27) ∧ final.bus.machine.arch.ip=BitVec.ofNat 16 (target+27) ∧
      FullImageInternSearchResources image (nativeInternAppendedSemantic semantic token) final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.SymbolName final.bus.machine.arch semantic.finish token ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 (scratch+token.length+1) ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (semantic.finish+token.length+1) ∧ final.bus.machine.arch.regs .cx=0 ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      (∀ reg,reg≠.si → reg≠.di → reg≠.cx → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x59] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+27+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,returned,actualFound,_,returnedFound,returnedEq,base,_,_,_,_,_,window⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  subst returned
  have relative : target+25-image.layout.codeStart=target-image.layout.codeStart+25 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+25) [0xf3,0xa4] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using window) pre.projection.nativeCode
  obtain ⟨ret,retFound,retBase,retWindow,_⟩ := fullCompile_nativeInternReturnCode compiled
  have retEq : ret=target+27 := by rw [returnedFound] at retFound;exact (Except.ok.inj retFound).symm
  subst ret
  have retLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+27) [0x59] :=
    NativeSourceLiteralLoaded.of_code retBase retWindow pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0xf3 (by decide)
  have byte1 := literal 1 0xa4 (by decide)
  have byte2 := retLiteral 0 0x59 (by decide)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageInternMovsbBytes before.bus.machine (target+25) :=
    ⟨by simpa only [Nat.add_zero] using byte0,by simpa only [Nat.add_assoc] using byte1⟩
  have bound : target+28≤65536 := by
    have size := congrArg List.length retWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2=0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0xf3] else [] := by simpa only [queued,decide_eq_true_eq] using queue
  have cursorInput : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25+(if queued then 1 else 0)) := by
    rw [cursor,entry]
    by_cases even : target%2=0 <;> simp [queued,even,BitVec.ofNat_add_ofNat]
  have oddQueued : queued=true → (target+25)%2=1 := by intro selected;have even : target%2=0 := of_decide_eq_true selected;omega
  obtain ⟨final,events,run,cpu,core,arch,worldEq,inputs,prefetch,idle,ack,boundary,bus,reset⟩ :=
    fullImage_intern_movsb_event_execution queued profiles haltProfile waitProfile bytes fixed (by omega) entry queueInput cursorInput oddQueued
      platform ready pre.projection.direction
  have actualArch : final.bus.machine.arch=SectorLisp.X86.internCopy before.bus.machine.arch := arch
  obtain ⟨retFound,_,resources,postKeyboard,ip,name,si,di,cx,segments,flags,regs,_,words⟩ :=
    fullCompile_intern_copy_execution compiled pre keyboard tokenRep nonempty source destination count order sourceEnd within fields found entry
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+26)))=0x59 :=
    (fullImageCode_word_bytes before.bus.machine (target+26) fixed (by omega)).2.trans
      (by simpa only [Nat.add_zero,show target+26+1=target+27 by omega] using byte2)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0x59] else []) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp only [fullImageInternMovsbConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      exact congrArg (fun byte : Byte => [byte]) high
    · have aligned : (target+25)%2=0 := by omega
      simp [fullImageInternMovsbConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+27+(if target%2=0 then 1 else 0)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp only [fullImageInternMovsbConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+25+1) 2
    · have aligned : (target+25)%2=0 := by omega
      simp only [fullImageInternMovsbConsumed,queued,even,decide_false,ite_false,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+25) 2
  have postReady := fullImage_intern_movsb_returned_ready queued (target+25) profiles ready arch worldEq inputs idle ack boundary bus reset
  refine ⟨final,events,run,cpu,core,.cpu cpu (.zero _ world),actualArch,retFound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,naturalQueue,naturalCursor,postReady,?_⟩
  all_goals rw [actualArch]
  · exact ip
  · exact resources
  · exact name
  · exact si
  · exact di
  · exact cx
  · exact segments
  · exact flags
  · exact regs
  · exact words
  · exact postKeyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_movsb_source_events
