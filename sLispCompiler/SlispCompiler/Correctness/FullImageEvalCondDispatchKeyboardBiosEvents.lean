import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageEvalCondDispatchBiosEvents
import SlispCompiler.Correctness.FullImageBackwardBranchLiveBiosEvents

/- Current RAM CMP/JE frames. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_eval_cond_compare_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (entry : before.bus.machine.arch.ip=424)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=427 ∧
      final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x74 427 428 ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ := fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  let final := fullImageNativeCmpAxReturned false profiles 424 18 before
  have run := fullImage_native_cmp_ax_event_step false profiles haltProfile waitProfile cmpBytes fixed (by decide)
    quiet.queue (by rw [quiet.cursor,entry];rfl) (by simp) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_native_cmp_ax_returned_core false profiles 424 18 before cmpBytes entry
  have cpu := fullImage_native_cmp_ax_returned_cpu 18 false profiles 424 before cmpBytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_cmp_ax_returned_frame profiles false 424 18 before
  have finalIP : final.bus.machine.arch.ip=427 := by rw [ip,entry];rfl
  have zero : final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) := by
    rw [arch,fullImage_native_cmp_ax_arch];rfl
  have common := pre.readonly_control memory segments regs (by rw [arch,fullImage_native_cmp_ax_arch];rfl)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have queue := fullImage_native_cmp_ax_returned_fresh_queue profiles before 424 18 0x74 fixed (by decide) condBytes.1
  have ready := fullImage_native_cmp_ax_returned_ready false profiles 424 18 before quiet.toNativeReady
  exact ⟨final,_,run,core,bios,finalIP,zero,regs,segments,memory,common,words,
    ready.queued (by simpa using queue.1) (by simpa using queue.2) finalIP,keyboard.memory_frame memory⟩

theorem fullCompile_eval_cond_branch_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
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
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (if before.bus.machine.arch.flags.zero then FullImageGcRecursiveEventQuiet before final else FullImagePairlisQueuedQuiet before final 0x52 429 430) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ :=
    fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  obtain ⟨final,event,run,core,bios,arch,common,prefetch,words,ready⟩ :=
    fullImage_backward_branch_live_bios_execution .equal true biosWorld profiles haltProfile waitProfile
      pre condBytes fixed (by decide) entry quiet.queue (by exact quiet.cursor) (by intro h;decide) platform quiet.toNativeReady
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
    · simp only [Bool.false_eq_true,↓reduceIte]
      have queue : final.bus.machine.prefetch.bytes=[0x52] := by
        rw [prefetch]
        simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.conditionHolds,zero,
          fullImageBackwardBranchConsumed,fullImageGcPairConsumed]
        exact high
      have next : final.bus.machine.prefetch.nextOffset=430 := by
        rw [prefetch]
        simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.conditionHolds,zero,
          fullImageBackwardBranchConsumed,fullImageGcPairConsumed]
      exact ready.queued queue next (by simpa [zero] using ip)
    · simp only [↓reduceIte]
      apply ready.fresh
      · rw [prefetch];simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.conditionHolds,zero]
      · rw [prefetch,architecture];simp [FullImageBackwardBranchKind.taken,FullImageBackwardBranchKind.condition,ControlFlow.conditionHolds,zero]
  exact ⟨final,event,run,core,bios,architecture,ip,frames.1,frames.2.1,frames.2.2.1,
    frames.2.2.2,common,words,returnedQuiet,keyboard.memory_frame frames.2.2.1⟩

theorem fullCompile_eval_cond_dispatch_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (entry : before.bus.machine.arch.ip=424)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=(if (before.bus.machine.arch.regs .ax-18)==0 then 390 else 429) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (if (before.bus.machine.arch.regs .ax-18)==0 then FullImageGcRecursiveEventQuiet before final
        else FullImagePairlisQueuedQuiet before final 0x52 429 430) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨middle,event1,run1,core1,bios1,ip1,zero1,regs1,segments1,memory1,common1,words1,quiet1,keyboard1⟩ :=
    fullCompile_eval_cond_compare_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled pre keyboard entry platform quiet
  have queued : FullImagePairlisQueuedQuiet middle middle 0x74 427 428 := {quiet1 with inputs:=rfl}
  obtain ⟨final,event2,run2,core2,bios2,arch2,ip2,regs2,segments2,memory2,flags2,common2,words2,quiet2,keyboard2⟩ :=
    fullCompile_eval_cond_branch_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled common1 keyboard1 ip1 platform queued
  have ip : final.bus.machine.arch.ip=(if (before.bus.machine.arch.regs .ax-18)==0 then 390 else 429) := by rw [ip2,zero1]
  have zero : final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) := by rw [flags2,zero1]
  have returnedQuiet : if (before.bus.machine.arch.regs .ax-18)==0 then FullImageGcRecursiveEventQuiet before final
      else FullImagePairlisQueuedQuiet before final 0x52 429 430 := by
    rw [zero1] at quiet2
    cases flag : ((before.bus.machine.arch.regs .ax-18)==0)
    · simp only [flag,Bool.false_eq_true,↓reduceIte] at quiet2 ⊢
      have ready := quiet1.toNativeReady.trans quiet2.toNativeReady
      exact ready.queued quiet2.queue quiet2.cursor quiet2.entry
    · simp only [flag,↓reduceIte] at quiet2 ⊢
      have ready := quiet1.toNativeReady.trans quiet2.toNativeReady
      exact ready.fresh quiet2.queue quiet2.cursor
  have bios : SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append bios1 bios2
  exact ⟨final,_,RunControl.Steps.next run1 (.next run2 (.refl _)),
    SectorLisp.X86.ArchitectureCore.Steps.succ core1 (.succ core2 (.zero _)),bios,ip,regs2.trans regs1,segments2.trans segments1,
    memory2.trans memory1,zero,common2,fun offset => (words2 offset).trans (words1 offset),returnedQuiet,keyboard2⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_cond_compare_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_eval_cond_branch_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_eval_cond_dispatch_keyboard_bios_events
