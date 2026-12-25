import SlispCompiler.Correctness.FullImageNativeXorAlCpu
import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu

/- Actual XOR147 converts CR13 to LF10 and retains the next B4 opcode.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_put_lf_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=147)
    (cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=13)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.putLfState auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=149 ∧ SectorLisp.X86.readByteReg final.bus.machine.arch .al=10 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .ah=SectorLisp.X86.readByteReg before.bus.machine.arch .ah ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[0xb4] ∧ final.bus.machine.prefetch.nextOffset=150 := by
  have window := fullCompile_print_body_originalWindow (offset:=147) (length:=3) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImageNativeXorAlBytes before.bus.machine 147 := by
    constructor <;> rw [pre.codeSegment]
    · exact (window 0 (by decide)).trans (by decide)
    · exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_native_xor_al_execution (auxiliary:=auxiliary) false profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_cpu_step_restrict (fullImage_native_xor_al_returned_cpu false profiles 147 auxiliary before bytes entry) core
  have actual : final.bus.machine.arch=SectorLisp.X86.putLfState auxiliary before.bus.machine.arch := arch
  have ip : final.bus.machine.arch.ip=149 := by rw [actual];change before.bus.machine.arch.ip+2=149;rw [entry];rfl
  have frame := SectorLisp.X86.put_lf_frame before.bus.machine.arch auxiliary
  have character := SectorLisp.X86.put_lf_character auxiliary cr
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 148)=0xb4 := by
    have pair := fullImageCode_word_bytes before.bus.machine 148 fixed (by decide)
    have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 149)=0xb4 := by
      rw [pre.codeSegment];exact (window 2 (by decide)).trans (by decide)
    exact pair.2.trans following
  have queues : final.bus.machine.prefetch.bytes=[0xb4] ∧ final.bus.machine.prefetch.nextOffset=150 := by
    rw [prefetch]
    change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (148 : Word))]=[0xb4] ∧ (150 : Word)=150
    exact ⟨congrArg (fun byte : Byte => [byte]) high,rfl⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),actual,ip,by rw [actual];exact character.1,
    by rw [actual];exact character.2,by rw [actual];exact frame.2.2.1,
    by rw [actual];rfl,by rw [actual];rfl,common,loaded,words,ready,queues.1,queues.2⟩
end SlispCompiler.Correctness
