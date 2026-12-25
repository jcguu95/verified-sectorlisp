import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageNativeTestSiExecutionResources
import SlispCompiler.Correctness.FullImageNativeTestSiCpu

/- Actual fresh TEST134 consumes85F6 and leaves the fresh JS136 boundary.
Its independent auxiliary flag is retained. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_tail_test_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=134)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestSiInstruction 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=136 ∧
      final.bus.machine.arch.flags.sign=decide (32768≤(before.bus.machine.arch.regs .si).toNat) ∧
      final.bus.machine.arch.flags.zero=(before.bus.machine.arch.regs .si==0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=136 := by
  have window := fullCompile_print_body_originalWindow (offset:=134) (length:=2) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImageNativeTestSiBytes before.bus.machine 134 := by
    constructor <;> rw [pre.codeSegment]
    · exact (window 0 (by decide)).trans (by decide)
    · exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_native_test_si_execution_execution_resources (auxiliary:=auxiliary) false profiles haltProfile waitProfile
      pre data bytes fixed (by decide) entry quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    fullImage_native_cpu_step_restrict (fullImage_native_test_si_returned_cpu false profiles 134 auxiliary before bytes entry) core
  have ip : final.bus.machine.arch.ip=136 := by rw [arch];change before.bus.machine.arch.ip+2=136;rw [entry];rfl
  have sign := (congrArg (fun state : ArchitecturalState => state.flags.sign) arch).trans (fullImage_test_si_sign auxiliary before.bus.machine.arch)
  have zero : final.bus.machine.arch.flags.zero=(before.bus.machine.arch.regs .si==0) := by
    rw [arch];change ((before.bus.machine.arch.regs .si &&& before.bus.machine.arch.regs .si)==0)=_;rw [BitVec.and_self]
  have queues : final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=136 := by rw [prefetch];exact ⟨rfl,rfl⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),arch,ip,sign,zero,by rw [arch];rfl,
    by rw [arch];rfl,by rw [arch];rfl,common,loaded,words,ready,queues.1,queues.2⟩
end SlispCompiler.Correctness
