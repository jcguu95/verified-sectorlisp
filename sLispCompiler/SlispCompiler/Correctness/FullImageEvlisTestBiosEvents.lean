import SlispCompiler.Correctness.FullImageNativeTestDiFrames
import SlispCompiler.Correctness.FullImageEvlisReturnCode
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_native_test_di_returned_cpu (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageNativeTestDiBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_native_test_di_returned_arch,fullImage_native_test_di_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x85,0xff] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x85,0xff]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageTestDiInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨auxiliary,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩


/-- Odd223 TEST derives both ZF from DI and the real queued74/cursor226. -/
theorem fullCompile_evlis_test_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=225 ∧
      (final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .di=0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x74 225 226 := by
  have window := fullCompile_evlisDispatch_originalWindow compiled pre.runtimeWrites
  have bytes : FullImageNativeTestDiBytes before.bus.machine 223 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 0 (by decide)
    · exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_native_test_di_execution (auxiliary:=auxiliary) false profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_test_di_returned_cpu false profiles 223 auxiliary before bytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ip : final.bus.machine.arch.ip=225 := by rw [arch];change before.bus.machine.arch.ip+2=225;rw [entry];rfl
  have zero : final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .di=0 := by
    rw [arch];exact SectorLisp.X86.evlis_test_zero auxiliary before.bus.machine.arch
  have word : fullImageFreshTripleWord before.bus.machine 224=0x74ff := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 224+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 225 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 224)=0xff at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 225)=0x74 at high
    rw [low,high];rfl
  have queue : final.bus.machine.prefetch.bytes=[0x74] := by
    rw [prefetch]
    change (fullImageGcPairConsumed before.bus.machine 224 (fullImageFreshTripleWord before.bus.machine 224)).prefetch.bytes=[0x74]
    rw [word];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=226 := by rw [prefetch];rfl
  exact ⟨final,event,run,core,bios,arch,ip,zero,by rw [arch];rfl,common,loaded,words,ready.queued queue cursor ip⟩

end SlispCompiler.Correctness
