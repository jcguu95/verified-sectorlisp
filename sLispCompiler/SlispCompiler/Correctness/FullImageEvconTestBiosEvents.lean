import SlispCompiler.Correctness.FullImageEvconReturnCode
import SlispCompiler.Correctness.FullImageNativeTestAxFrames
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Real TEST39885C0 supplies ZF from AX for either undefined AF choice,
while actualalignedtwo-byte fetch leavesfresh400 andallsource/callerwords. -/
theorem fullCompile_evcon_test_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=398)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=400 ∧
      (final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .ax=0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have window := fullCompile_evconReturn_originalWindow compiled pre.runtimeWrites
  have bytes : FullImageNativeTestAxBytes before.bus.machine 398 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 1 (by decide)
    · exact window 2 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_native_test_ax_execution (auxiliary:=auxiliary) false profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_test_ax_returned_cpu false profiles 398 auxiliary before bytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ip : final.bus.machine.arch.ip=400 := by rw [arch];change before.bus.machine.arch.ip+2=400;rw [entry];rfl
  have zero : final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .ax=0 := by
    rw [arch];change (SectorLisp.X86.evalAtomTest auxiliary before.bus.machine.arch).flags.zero=true ↔ _
    exact (SectorLisp.X86.eval_atom_test_flags auxiliary before.bus.machine.arch).1
  have regs : final.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [arch];rfl
  have queue : final.bus.machine.prefetch.bytes=[] := by rw [prefetch];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=400 := by rw [prefetch];rfl
  exact ⟨final,event,run,core,bios,ip,zero,regs,common,loaded,words,ready.fresh queue (cursor.trans ip.symm)⟩

end SlispCompiler.Correctness
