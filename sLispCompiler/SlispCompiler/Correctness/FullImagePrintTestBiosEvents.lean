import SlispCompiler.Correctness.FullImageEvlisTestBiosEvents
import SlispCompiler.Correctness.FullImagePrintCode
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Queued161 TEST derives both ZF from DI and the real queued75/cursor164. -/
theorem fullCompile_print_test_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=161)
    (queueBefore : before.bus.machine.prefetch.bytes=[0x85]) (cursorBefore : before.bus.machine.prefetch.nextOffset=162)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=163 ∧
      (final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .di=0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x75 163 164 := by
  have window := fullCompile_print_originalWindow compiled pre.runtimeWrites (offset:=161) (length:=3) (by decide) (by decide)
  have bytes : FullImageNativeTestDiBytes before.bus.machine 161 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 0 (by decide)
    · exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_native_test_di_execution (auxiliary:=auxiliary) true profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      queueBefore cursorBefore (by intro _;decide) platform quiet
  have cpu := fullImage_native_test_di_returned_cpu true profiles 161 auxiliary before bytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ip : final.bus.machine.arch.ip=163 := by rw [arch];change before.bus.machine.arch.ip+2=163;rw [entry];rfl
  have zero : final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .di=0 := by
    rw [arch];exact SectorLisp.X86.evlis_test_zero auxiliary before.bus.machine.arch
  have word : fullImageFreshTripleWord before.bus.machine 162=0x75ff := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 162+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 163 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 162)=0xff at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 163)=0x75 at high
    rw [low,high];rfl
  have queue : final.bus.machine.prefetch.bytes=[0x75] := by
    rw [prefetch]
    change (fullImageGcPairConsumed before.bus.machine 162 (fullImageFreshTripleWord before.bus.machine 162)).prefetch.bytes=[0x75]
    rw [word];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=164 := by rw [prefetch];rfl
  exact ⟨final,event,run,core,bios,arch,ip,zero,by rw [arch];rfl,common,loaded,words,ready.queued queue cursor ip⟩

end SlispCompiler.Correctness
