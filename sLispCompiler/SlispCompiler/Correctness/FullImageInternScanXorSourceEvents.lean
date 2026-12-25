import SlispCompiler.Correctness.FullImageXorAxBiosEvents
import SlispCompiler.Correctness.FullImageInternSkipBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternSearchResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual31 C0 clears AX and preserves the source AE prefetch.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_scan_xor_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+27))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0x31] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+27+(if target%2=0 then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageXorAxReturned (decide (target%2=0)) profiles (target+27) false before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageXorAxArch false before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+29) ∧ final.bus.machine.arch.regs .ax=0 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0xae] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,_,base,window,scanWindow,_⟩ := fullCompile_nativeInternSkipCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have pair : (image.code.drop (target-image.layout.codeStart+27)).take 2=[0x31,0xc0] := by
    simpa [List.drop_take,List.drop_drop,Nat.add_assoc] using congrArg (List.drop 1) window
  have one : (image.code.drop (target-image.layout.codeStart+29)).take 1=[0xae] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 1) scanWindow
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+27) [0x31,0xc0] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using pair) pre.projection.nativeCode
  have literalAe : NativeSourceLiteralLoaded image before.bus.machine.arch (target+29) [0xae] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using one) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0x31 (by simp)
  have byte1 := literal 1 0xc0 (by simp)
  have byteAe := literalAe 0 0xae (by simp)
  rw [←cs] at byte0 byte1 byteAe
  have bytes : FullImageXorAxBytes before.bus.machine (target+27) := ⟨by simpa only [Nat.add_zero] using byte0,byte1⟩
  have bound : target+29+1≤65536 := by
    have size := congrArg List.length one
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2=0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x31] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have cursorInput : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+27+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using cursor
  have oddQueued : queued=true → (target+27)%2=1 := by
    intro h;have even : target%2=0 := of_decide_eq_true h;omega
  let final := fullImageXorAxReturned queued profiles (target+27) false before
  have run := fullImage_xor_ax_event_step queued (auxiliary:=false) profiles haltProfile waitProfile bytes fixed (by omega) queueInput cursorInput oddQueued ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_xor_ax_returned_core queued profiles (target+27) false before bytes entry
  have cpu := fullImage_xor_ax_returned_cpu queued profiles (target+27) false before bytes entry
  obtain ⟨arch,prefetch,registers,segments,memory,ip,_,_⟩ := fullImage_xor_ax_returned_frame profiles queued (target+27) false before
  have ax : final.bus.machine.arch.regs .ax=0 := by rw [registers];simp [SectorLisp.X86.setReg]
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
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+27+1)))=0xae :=
    (fullImageCode_word_bytes before.bus.machine (target+27+1) fixed (by omega)).2.trans (by simpa [Nat.add_assoc] using byteAe)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0xae] else []) := by
    rw [prefetch];by_cases even : target%2=0
    · simp [fullImageXorAxConsumed,queued,even,fullImageGcPairConsumed,high]
    · have aligned : (target+27)%2=0 := by omega
      simp [fullImageXorAxConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29+(if target%2=0 then 1 else 0)) := by
    rw [prefetch];by_cases even : target%2=0
    · simp only [fullImageXorAxConsumed,queued,even,decide_true,ite_true,fullImageGcPairConsumed]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+27+1) 2
    · have aligned : (target+27)%2=0 := by omega
      simp only [fullImageXorAxConsumed,queued,even,decide_false,Bool.false_eq_true,ite_false,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+27) 2
  have postIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+29) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+27) 2
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),arch,postIp,ax,regs,memory,segments,resources,tokenPost,words,naturalQueue,naturalCursor,
    fullImage_xor_ax_returned_ready queued profiles (target+27) false before ready,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_scan_xor_source_events
