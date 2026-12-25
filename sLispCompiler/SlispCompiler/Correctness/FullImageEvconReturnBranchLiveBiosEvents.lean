import SlispCompiler.Correctness.FullImageEvconReturnBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageRel14BranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconRestoreLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconTestLiveBiosEvents

/- Current heap interfaces for actual Evcon execution. Original proofs and
loader snapshot preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_return_branch_live_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=400)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 388 else 402) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have window := fullCompile_evconReturn_originalWindow compiled pre.runtimeWrites
  have bytes : FullImageRel14BranchBytes .equal before.bus.machine 400 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 3 (by decide)
    · exact window 4 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,bios,arch,common,prefetch,words,ready⟩ :=
    fullImage_rel14_branch_live_bios_execution .equal false biosWorld profiles haltProfile waitProfile pre bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 388 else 402) := by
    rw [arch]
    change (SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 242)) 2 before.bus.machine.arch).ip=_
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero,entry,SectorLisp.X86.signedByte]
  have regs : final.bus.machine.arch.regs=before.bus.machine.arch.regs := by
    rw [arch]
    cases zero : before.bus.machine.arch.flags.zero <;> simp [FullImageRel14BranchKind.coreInstruction,FullImageRel14BranchKind.coreCondition,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
      SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero]
  have queue : final.bus.machine.prefetch.bytes=[] := by
    rw [prefetch]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [FullImageRel14BranchKind.taken,FullImageRel14BranchKind.condition,ControlFlow.conditionHolds,zero,
        fullImageRel14BranchConsumed,fullImageFreshTwoConsumed]
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch,arch,←fullImage_rel14_branch_arch]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [FullImageRel14BranchKind.taken,FullImageRel14BranchKind.condition,ControlFlow.conditionHolds,zero,
        fullImageRel14BranchConsumed,fullImageFreshTwoConsumed,fullImageRel14BranchArch,ControlFlow.conditionalData,
        ControlFlow.branchTaken,ControlFlow.nextIP,SectorLisp.X86.setIp,entry]
  exact ⟨final,event,run,core,bios,ip,regs,common,words,ready.fresh queue cursor⟩

end SlispCompiler.Correctness
