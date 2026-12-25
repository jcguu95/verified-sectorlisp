import SlispCompiler.Correctness.FullImageBackwardBranchBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_backward_equal_frames (st : SectorLisp.X86.State) :
    (fullImageBackwardBranchArch .equal st).regs=st.regs ∧
    (fullImageBackwardBranchArch .equal st).segments=st.segments ∧
    (fullImageBackwardBranchArch .equal st).memory=st.memory ∧
    (fullImageBackwardBranchArch .equal st).flags=st.flags := by
  cases zero : st.flags.zero <;> simp [fullImageBackwardBranchArch,FullImageBackwardBranchKind.condition,
    ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero,SectorLisp.X86.setIp]

/-- Actual original JE422 selects 385 from the existing ZF; both choices
    retain real RAM fetch provenance and the same CPU/event/BIOS successor. -/
theorem fullCompile_eval_quote_branch_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=422)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=fullImageBackwardBranchArch .equal before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 385 else 424) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ :=
    fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  obtain ⟨final,event,run,core,bios,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_backward_branch_bios_execution .equal false biosWorld profiles haltProfile waitProfile
      pre data quoteBytes fixed (by decide) entry quiet.queue (by rw [quiet.cursor,entry];rfl) (by simp) platform quiet.toNativeReady
  have architecture : final.bus.machine.arch=fullImageBackwardBranchArch .equal before.bus.machine.arch :=
    arch.trans (fullImage_backward_branch_arch _ _).symm
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 385 else 424) := by
    rw [architecture]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [fullImageBackwardBranchArch,FullImageBackwardBranchKind.condition,ControlFlow.conditionalData,
        ControlFlow.branchTaken,ControlFlow.conditionHolds,ControlFlow.nextIP,ControlFlow.signedDisplacement,zero,entry,SectorLisp.X86.setIp]
  obtain ⟨regs,segments,memory,flags⟩ := fullImage_backward_equal_frames before.bus.machine.arch
  have frames : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [architecture];exact ⟨regs,segments,memory,flags⟩
  have returnedQuiet : FullImageGcRecursiveEventQuiet before final := by
    apply ready.fresh
    · rw [prefetch]
      cases zero : before.bus.machine.arch.flags.zero <;>
        simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero,
          fullImageBackwardBranchConsumed,fullImageFreshTwoConsumed]
    · rw [prefetch]
      cases zero : before.bus.machine.arch.flags.zero <;>
        simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero,
          fullImageBackwardBranchConsumed,fullImageFreshTwoConsumed,architecture,fullImageBackwardBranchArch,
          ControlFlow.conditionalData,ControlFlow.nextIP,SectorLisp.X86.setIp,entry]
  exact ⟨final,event,run,core,bios,architecture,ip,frames.1,frames.2.1,frames.2.2.1,
    frames.2.2.2,common,loaded,words,returnedQuiet⟩

/-- Actual original JE427 selects 390 from the existing ZF; both choices
    retain real RAM fetch provenance and the same CPU/event/BIOS successor. -/
theorem fullCompile_eval_cond_branch_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=427)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x74 427 428) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=fullImageBackwardBranchArch .equal before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 390 else 429) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (if before.bus.machine.arch.flags.zero then FullImageGcRecursiveEventQuiet before final else FullImagePairlisQueuedQuiet before final 0x52 429 430) := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ :=
    fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  obtain ⟨final,event,run,core,bios,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_backward_branch_bios_execution .equal true biosWorld profiles haltProfile waitProfile
      pre data condBytes fixed (by decide) entry quiet.queue (by exact quiet.cursor) (by intro h;decide) platform quiet.toNativeReady
  have architecture : final.bus.machine.arch=fullImageBackwardBranchArch .equal before.bus.machine.arch :=
    arch.trans (fullImage_backward_branch_arch _ _).symm
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 390 else 429) := by
    rw [architecture]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [fullImageBackwardBranchArch,FullImageBackwardBranchKind.condition,ControlFlow.conditionalData,
        ControlFlow.branchTaken,ControlFlow.conditionHolds,ControlFlow.nextIP,ControlFlow.signedDisplacement,zero,entry,SectorLisp.X86.setIp]
  obtain ⟨regs,segments,memory,flags⟩ := fullImage_backward_equal_frames before.bus.machine.arch
  have frames : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [architecture];exact ⟨regs,segments,memory,flags⟩
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 428)=0x52 :=
    (fullImageCode_word_bytes before.bus.machine 428 fixed (by decide)).2.trans pushByte
  have cursor : (BitVec.ofNat 16 (427+1) : Word)+2=430 := by decide
  have returnedQuiet : if before.bus.machine.arch.flags.zero then FullImageGcRecursiveEventQuiet before final
      else FullImagePairlisQueuedQuiet before final 0x52 429 430 := by
    cases zero : before.bus.machine.arch.flags.zero
    · simp only [zero,Bool.false_eq_true,↓reduceIte]
      have queue : final.bus.machine.prefetch.bytes=[0x52] := by
        rw [prefetch]
        simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero,
          fullImageBackwardBranchConsumed,fullImageGcPairConsumed]
        exact high
      have next : final.bus.machine.prefetch.nextOffset=430 := by
        rw [prefetch]
        simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero,
          fullImageBackwardBranchConsumed,fullImageGcPairConsumed]
      exact ready.queued queue next (by simpa [zero] using ip)
    · simp only [zero,↓reduceIte]
      apply ready.fresh
      · rw [prefetch];simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero]
      · rw [prefetch,architecture];simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.branchTaken,ControlFlow.conditionHolds,zero]
  exact ⟨final,event,run,core,bios,architecture,ip,frames.1,frames.2.1,frames.2.2.1,
    frames.2.2.2,common,loaded,words,returnedQuiet⟩

end SlispCompiler.Correctness
