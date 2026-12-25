import SlispCompiler.Correctness.FullImageNativeBranchFrames
import SlispCompiler.Correctness.FullImageInternCompareSourceEvents
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternCompareBytes
import SlispCompiler.Correctness.FullImageInternSearchResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual candidate count/candidate moves retain the saved-frontier resource
contract and the natural prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_cmpsb_branch_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+18))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x74]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+18+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageNativeBranchReturned .equal (decide (target%2≠0)) profiles (target+18) before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageNativeBranchArch .equal before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then BitVec.ofNat 16 (target+23) else BitVec.ofNat 16 (target+20)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.zero then [] else if target%2=0 then [] else [0xe9]) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.zero then BitVec.ofNat 16 (target+23)
        else BitVec.ofNat 16 (target+20+(if target%2=0 then 0 else 1))) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,base,compareWindow⟩ := fullCompile_nativeInternCompareCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have fiveWindow : (image.code.drop (target-image.layout.codeStart+16)).take 5=[0xf3,0xa6,0x74,3,0xe9] := by
    simpa [List.take_take,List.map_append] using congrArg (List.take 5) compareWindow
  have threeWindow : (image.code.drop (target-image.layout.codeStart+18)).take 3=[0x74,3,0xe9] := by
    simpa [List.drop_take,List.drop_drop,Nat.add_assoc] using congrArg (List.drop 2) fiveWindow
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+18) [0x74,3,0xe9] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using threeWindow) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte0 := literal 0 0x74 (by simp)
  have byte1 := literal 1 3 (by simp)
  have byte2 := literal 2 0xe9 (by simp)
  rw [←cs] at byte0 byte1 byte2
  have bytes : FullImageNativeBranchBytes .equal before.bus.machine (target+18) :=
    ⟨by simpa only [Nat.add_zero,FullImageNativeBranchKind.opcode] using byte0,byte1⟩
  have bound : target+18+3≤65536 := by
    have size := congrArg List.length threeWindow
    simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let queued : Bool := decide (target%2≠0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x74] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have nextOffset : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+18)+(if queued then 1 else 0)) := by
    by_cases even : target%2=0 <;> simpa [queued,even] using cursor
  have parity : (target+18)%2=target%2 := by simp [Nat.add_mod]
  have oddQueued : queued=true → (target+18)%2=1 := by
    intro h;have odd : target%2≠0 := of_decide_eq_true h;omega
  let final := fullImageNativeBranchReturned .equal queued profiles (target+18) before
  have run := fullImage_native_branch_event_step .equal queued profiles haltProfile waitProfile bytes fixed (by omega)
    queueInput nextOffset oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_branch_returned_core .equal queued profiles (target+18) before bytes entry
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base FullImageNativeBranchKind.equal.coreInstruction,2) := by
    have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x74,3] := by
      unfold SectorLisp.X86.fetch
      rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
      simp only [List.map_cons,List.map_nil]
      rw [entry,BitVec.ofNat_add_ofNat (target+18) 0,BitVec.ofNat_add_ofNat (target+18) 1]
      simp only [Nat.add_zero,bytes.1,bytes.2];rfl
    have actual := fullImage_native_branch_core_decode .equal ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
    change SectorLisp.X86.ArchitectureCore.decode ([0x74,3]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=_ at actual
    rw [←fetched,List.take_append_drop] at actual
    exact actual
  obtain ⟨arch,regs,segments,memory,flags,_,_⟩ := fullImage_native_branch_returned_frame .equal queued profiles (target+18) before
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch,fullImage_native_branch_arch];exact fullImageCons_base_cpu decoded
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then BitVec.ofNat 16 (target+23) else BitVec.ofNat 16 (target+20)) := by
    rw [arch]
    cases z : before.bus.machine.arch.flags.zero <;>
      simp [fullImageNativeBranchArch,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
        ControlFlow.nextIP,ControlFlow.signedDisplacement,FullImageNativeBranchKind.condition,SectorLisp.X86.setIp,z,entry]
    all_goals simp only [BitVec.ofNat_add_ofNat]
  have resources := pre.readonly_frame compiled memory segments (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx)
    (congrArg (fun f => f.direction) flags)
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+18+1)))=(0xe9 : Byte) :=
    (fullImageCode_word_bytes before.bus.machine (target+18+1) fixed (by omega)).2.trans
      (by simpa using byte2)
  have q := fullImage_native_branch_returned_queue .equal queued profiles (target+18) before
  have naturalQueue : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.zero then [] else if target%2=0 then [] else [0xe9]) := by
    rw [q]
    cases z : before.bus.machine.arch.flags.zero
    · simp only [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,z,Bool.false_eq_true,ite_false]
      by_cases even : target%2=0
      · have aligned : (target+18)%2=0 := parity.trans even
        simp [fullImageNativeBranchConsumed,queued,even,aligned,fullImageFreshTwoConsumed]
      · have selected : queued=true := by simp [queued,even]
        simp only [fullImageNativeBranchConsumed,selected,ite_true,fullImageGcPairConsumed,even,ite_false]
        exact congrArg (fun b : Byte => [b]) high
    · simp [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,z]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.zero then BitVec.ofNat 16 (target+23)
      else BitVec.ofNat 16 (target+20+(if target%2=0 then 0 else 1))) := by
    rw [q]
    cases z : before.bus.machine.arch.flags.zero
    · simp only [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,z,Bool.false_eq_true,ite_false]
      by_cases even : target%2=0
      · have aligned : (target+18)%2=0 := parity.trans even
        simp only [fullImageNativeBranchConsumed,queued,even,aligned,ite_true,fullImageFreshTwoConsumed,Nat.add_zero]
        simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+18) 2
      · have selected : queued=true := by simp [queued,even]
        simp only [fullImageNativeBranchConsumed,selected,ite_true,fullImageGcPairConsumed,even,ite_false]
        simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+18+1) 2
    · simp only [FullImageNativeBranchKind.taken,FullImageNativeBranchKind.condition,ControlFlow.conditionHolds,z,ite_true]
      have actualIp := ip
      rw [arch] at actualIp
      simpa [z] using actualIp
  exact ⟨final,_,rfl,run,cpu,core,.cpu cpu (.zero _ world),arch,
    ip,regs,memory,segments,flags,resources,tokenPost,words,
    naturalQueue,naturalCursor,fullImage_native_branch_returned_ready .equal queued profiles (target+18) before ready,
    keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_cmpsb_branch_source_events
