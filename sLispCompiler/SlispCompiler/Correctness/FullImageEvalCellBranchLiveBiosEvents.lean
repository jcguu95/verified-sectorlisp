import SlispCompiler.Correctness.FullImageEvalCellBranchBiosEvents
import SlispCompiler.Correctness.FullImageBackwardBranchLiveBiosEvents

/- Current heap/caller execution interfaces. Original conditional proofs and
the loader snapshot remain unchanged. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_eval_quote_branch_live_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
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
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ :=
    fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  obtain ⟨final,event,run,core,bios,arch,common,prefetch,words,ready⟩ :=
    fullImage_backward_branch_live_bios_execution .equal false biosWorld profiles haltProfile waitProfile
      pre  quoteBytes fixed (by decide) entry quiet.queue (by rw [quiet.cursor,entry];rfl) (by simp) platform quiet.toNativeReady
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
    frames.2.2.2,common,words,returnedQuiet⟩

end SlispCompiler.Correctness
