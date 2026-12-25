import SlispCompiler.Correctness.FullImageAtomTailCode
import SlispCompiler.Correctness.FullImageEvlisTestBiosEvents
import SectorLisp.X86.AtomTailRefinement

/- Actual ATOM TEST fetch, current resources and JNS successor.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Odd367 TEST executes actual DI and retains the real JNS79/cursor370. -/
theorem fullCompile_atom_test_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=367)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.atomTail1 auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=369 ∧
      final.bus.machine.arch.flags.sign=decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x79 369 370 := by
  have window := fullCompile_atomTail_originalWindow compiled pre.runtimeWrites (offset:=367) (length:=7) (by decide)
  have bytes : FullImageNativeTestDiBytes before.bus.machine 367 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 0 (by decide)
    · exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_native_test_di_execution (auxiliary:=auxiliary) false profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_test_di_returned_cpu false profiles 367 auxiliary before bytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ip : final.bus.machine.arch.ip=369 := by rw [arch];change before.bus.machine.arch.ip+2=369;rw [entry];rfl
  have sign : final.bus.machine.arch.flags.sign=decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) := by
    rw [arch];exact SectorLisp.X86.atom_tail_sign auxiliary before.bus.machine.arch
  have word : fullImageFreshTripleWord before.bus.machine 368=0x79ff := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 368+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 369 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 368)=0xff at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 369)=0x79 at high
    rw [low,high];rfl
  have queue : final.bus.machine.prefetch.bytes=[0x79] := by
    rw [prefetch]
    change (fullImageGcPairConsumed before.bus.machine 368 (fullImageFreshTripleWord before.bus.machine 368)).prefetch.bytes=[0x79]
    rw [word];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=370 := by rw [prefetch];rfl
  exact ⟨final,event,run,core,bios,arch,ip,sign,by rw [arch];rfl,common,loaded,words,ready.queued queue cursor ip⟩

end SlispCompiler.Correctness
