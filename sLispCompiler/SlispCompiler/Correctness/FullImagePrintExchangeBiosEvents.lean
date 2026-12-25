import SlispCompiler.Correctness.FullImagePrintXchgBiosEvents
import SlispCompiler.Correctness.FullImagePrintCode
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual PRINT159 swaps first pointer and argument marker, retaining TEST85.
Aided by Muse Spark and Codex. -/
theorem fullCompile_print_xchg_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=159)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.xchgReg .di .si) 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=161 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x85 161 162 := by
  have window := fullCompile_print_originalWindow compiled pre.runtimeWrites (offset:=159) (length:=4) (by decide) (by decide)
  have bytes : FullImagePrintXchgBytes before.bus.machine 159 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 0 (by decide)
    · exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_print_xchg_execution (auxiliary:=false) false profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_cpu_step_restrict (fullImage_print_xchg_returned_cpu false profiles 159 false before bytes entry) core
  have actual : final.bus.machine.arch=SectorLisp.X86.execute (.xchgReg .di .si) 2 before.bus.machine.arch := arch
  have ip : final.bus.machine.arch.ip=161 := by rw [actual];change before.bus.machine.arch.ip+2=161;rw [entry];rfl
  have word : fullImageFreshTripleWord before.bus.machine 160=0x85fe := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 160+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 161 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 160)=0xfe at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 161)=0x85 at high
    rw [low,high];rfl
  have queue : final.bus.machine.prefetch.bytes=[0x85] := by
    rw [prefetch]
    change (fullImageGcPairConsumed before.bus.machine 160 (fullImageFreshTripleWord before.bus.machine 160)).prefetch.bytes=[0x85]
    rw [word];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=162 := by rw [prefetch];rfl
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),actual,ip,by rw [actual];rfl,by rw [actual];rfl,
    by rw [actual];rfl,common,loaded,words,ready.queued queue cursor ip⟩
end SlispCompiler.Correctness
