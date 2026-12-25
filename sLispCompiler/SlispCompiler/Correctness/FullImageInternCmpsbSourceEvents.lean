import SlispCompiler.Correctness.FullImageInternCmpsbReturnedReady
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternCompareBytes
import SlispCompiler.Correctness.FullImageInternSearchResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual compiler CMPSB RAM-read iterations retain the saved-frontier resource
contract and the natural prefetch queue. Aided by Muse Spark and Codex. -/
private theorem cmpsb_loop_registers (n : Nat) (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg)
    (notSi : reg≠.si) (notDi : reg≠.di) (notCx : reg≠.cx) : (SectorLisp.X86.repeCmpsbLoop n st).regs reg=st.regs reg := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    let compared := SectorLisp.X86.setReg (SectorLisp.X86.cmpsbData st) .cx (st.regs .cx-1)
    have frame : compared.regs reg=st.regs reg := by
      simp [compared,SectorLisp.X86.cmpsbData,SectorLisp.X86.setFlags,SectorLisp.X86.setReg,notSi,notDi,notCx]
    change (if compared.flags.zero then SectorLisp.X86.repeCmpsbLoop n compared else compared).regs reg=st.regs reg
    cases z : compared.flags.zero
    · simp only [Bool.false_eq_true,ite_false];exact frame
    · simp only [ite_true];exact (ih compared).trans frame
theorem fullCompile_intern_cmpsb_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+16))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (.base (.base .repeCmpsb)) 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+16+2) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.si → reg≠.di → reg≠.cx → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [(0x74 : Byte)]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16+2+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,base,window⟩ := fullCompile_nativeInternCompareCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have threeWindow : (image.code.drop (target-image.layout.codeStart+16)).take 3=[0xf3,0xa6,0x74] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 3) window
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+16) [0xf3,0xa6,0x74] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using threeWindow) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0xf3 (by simp)
  have byte1 := literal 1 0xa6 (by simp)
  have byte2 := literal 2 0x74 (by simp)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageInternCmpsbBytes before.bus.machine (target+16) := ⟨by simpa only [Nat.add_zero] using byte0,byte1⟩
  have bound : target+16+3≤65536 := by
    have size := congrArg List.length threeWindow
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,cpu,core,arch,worldEq,inputs,prefetch,idle,ack,boundary,bus,reset⟩ :=
    fullImage_intern_cmpsb_event_execution false profiles haltProfile waitProfile bytes fixed (by omega) entry queue cursor (by simp)
      platform ready pre.projection.direction
  have loopFrame := SectorLisp.X86.repeCmpsbLoop_frame (before.bus.machine.arch.regs .cx).toNat before.bus.machine.arch
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];exact loopFrame.1
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];exact loopFrame.2.1
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];exact loopFrame.2.2.2.1
  have regs (reg : SectorLisp.X86.Reg) (notSi : reg≠.si) (notDi : reg≠.di) (notCx : reg≠.cx) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch];exact cmpsb_loop_registers _ _ reg notSi notDi notCx
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+16+2) := by
    rw [arch];change before.bus.machine.arch.ip+2=_;rw [entry];exact BitVec.ofNat_add_ofNat (target+16) 2
  have resources := pre.readonly_frame compiled memory segments (regs .bp (by decide) (by decide) (by decide))
    (regs .sp (by decide) (by decide) (by decide)) (regs .bx (by decide) (by decide) (by decide)) direction
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+16+1)))=0x74 :=
    (fullImageCode_word_bytes before.bus.machine (target+16+1) fixed (by omega)).2.trans (by simpa using byte2)
  have nextOffset : BitVec.ofNat 16 (target+16)+1=BitVec.ofNat 16 (target+16+1) := BitVec.ofNat_add_ofNat (target+16) 1
  have parity : (target+16)%2=target%2 := by omega
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x74]) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have aligned : (target+16)%2=0 := parity.trans even
      simp [fullImageInternCmpsbConsumed,even,aligned,fullImageFreshTwoConsumed]
    · have odd : (target+16)%2≠0 := by omega
      simp only [fullImageInternCmpsbConsumed,Bool.false_eq_true,ite_false,odd,even,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
      rw [nextOffset];exact congrArg (fun b : Byte => [b]) high
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16+2+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · have aligned : (target+16)%2=0 := parity.trans even
      simp only [fullImageInternCmpsbConsumed,Bool.false_eq_true,ite_false,even,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
      exact BitVec.ofNat_add_ofNat (target+16) 2
    · have odd : (target+16)%2≠0 := by omega
      simp only [fullImageInternCmpsbConsumed,Bool.false_eq_true,ite_false,odd,even,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
      rw [nextOffset];exact BitVec.ofNat_add_ofNat (target+16+1) 2
  have postReady := fullImage_intern_cmpsb_returned_ready false (target+16) profiles ready arch worldEq inputs idle ack boundary bus reset
  exact ⟨final,events,run,cpu,core,.cpu cpu (.zero _ world),arch,ip,regs,memory,segments,direction,resources,tokenPost,words,
    naturalQueue,naturalCursor,postReady,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_cmpsb_source_events
