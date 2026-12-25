import SlispCompiler.Correctness.FullImageShortBranchExecutionResources
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu

/- Actual JS136/F2 to124 and JE138/05 to145, both fresh even fetches.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_tail_branch_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve site target : Nat}
    {kind : FullImageShortBranchKind} {displacement : Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (location : (site=136 ∧ kind=.sign ∧ displacement=242 ∧ target=124) ∨
      (site=138 ∧ kind=.equal ∧ displacement=5 ∧ target=145))
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (kind.coreInstruction displacement) 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if kind.taken before.bus.machine.arch then target else site+2) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
  have bounds : 122≤site ∧ site+2≤170 := by rcases location with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩ <;> decide
  have window := fullCompile_print_body_originalWindow (offset:=site) (length:=2) compiled pre.runtimeWrites (Or.inl bounds)
  have bytes : FullImageShortBranchBytes displacement kind before.bus.machine site := by
    constructor <;> rw [pre.codeSegment]
    · exact (window 0 (by decide)).trans (by rcases location with ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩ <;> decide)
    · exact (window 1 (by decide)).trans (by rcases location with ⟨rfl,_,rfl,_⟩|⟨rfl,_,rfl,_⟩ <;> decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_short_branch_execution_execution_resources displacement kind false profiles haltProfile waitProfile
      pre data bytes fixed (by omega) entry quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_cpu_step_restrict
    (fullImage_short_branch_returned_cpu displacement kind false profiles site before bytes entry) core
  have actual : final.bus.machine.arch=fullImageShortBranchArch displacement kind before.bus.machine.arch :=
    arch.trans (fullImage_short_branch_arch displacement kind before.bus.machine.arch).symm
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (if kind.taken before.bus.machine.arch then target else site+2) := by
    rw [actual]
    rcases location with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · cases flag : before.bus.machine.arch.flags.sign <;>
        simp [fullImageShortBranchArch,FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,
          ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
          ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.setIp,entry,flag]
    · cases flag : before.bus.machine.arch.flags.zero <;>
        simp [fullImageShortBranchArch,FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,
          ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
          ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.setIp,entry,flag]
  have queues : final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch]
    by_cases taken : kind.taken before.bus.machine.arch=true
    · simp only [taken,ite_true];exact ⟨True.intro,by rw [actual]⟩
    · have no : kind.taken before.bus.machine.arch=false := Bool.eq_false_iff.mpr taken
      simp only [no,Bool.false_eq_true,ite_false]
      rw [ip];simp only [no,Bool.false_eq_true,ite_false]
      rcases location with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩ <;> exact ⟨rfl,rfl⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),arch,ip,by rw [actual];rfl,
    by rw [actual];rfl,by rw [actual];rfl,by rw [actual];rfl,common,loaded,words,ready,queues.1,queues.2⟩
end SlispCompiler.Correctness
