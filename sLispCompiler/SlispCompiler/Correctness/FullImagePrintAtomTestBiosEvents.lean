import SlispCompiler.Correctness.FullImageNativeTestAlCpu
import SlispCompiler.Correctness.FullImagePrintAtomLoadBiosEvents

/- Actual queued TEST AL175 from the compiler's runtime bytes.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_test_al_zero (auxiliary : Bool) (before : ArchitecturalState) :
    (fullImageTestAlArch auxiliary before).flags.zero=(SectorLisp.X86.readByteReg before .al==0) := by
  change ((SectorLisp.X86.readByteReg before .al &&& SectorLisp.X86.readByteReg before .al).toNat==0)=_
  rw [BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h;exact BitVec.eq_of_toNat_eq h
  · intro h;rw [h];rfl

theorem fullCompile_print_atom_test_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=175)
    (queue : before.bus.machine.prefetch.bytes=[0x84]) (cursor : before.bus.machine.prefetch.nextOffset=176)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageTestAlArch auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=177 ∧
      final.bus.machine.arch.flags.zero=(SectorLisp.X86.readByteReg before.bus.machine.arch .al==0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[0x75] ∧ final.bus.machine.prefetch.nextOffset=178 := by
  have window := fullCompile_print_body_originalWindow (offset:=175) (length:=3) compiled pre.runtimeWrites (Or.inr ⟨by decide,by decide⟩)
  have bytes : FullImageNativeTestAlBytes before.bus.machine 175 := by
    constructor
    · rw [pre.codeSegment];exact (window 0 (by decide)).trans (by decide)
    · rw [pre.codeSegment];exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,readyFinal⟩ :=
    fullImage_native_test_al_execution (auxiliary:=auxiliary) true profiles haltProfile waitProfile
      pre data bytes fixed (by decide) entry queue cursor (by intro _;decide) platform ready
  have cpu := fullImage_native_cpu_step_restrict
    (fullImage_native_test_al_returned_cpu true profiles 175 auxiliary before bytes entry) core
  have actual : final.bus.machine.arch=fullImageTestAlArch auxiliary before.bus.machine.arch :=
    arch.trans (fullImage_test_al_arch _ _).symm
  have ip : final.bus.machine.arch.ip=177 := by
    rw [actual];change before.bus.machine.arch.ip+2=177;rw [entry];rfl
  have zero := (congrArg (fun st : ArchitecturalState => st.flags.zero) actual).trans (fullImage_test_al_zero auxiliary before.bus.machine.arch)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 176)=0x75 := by
    have pair := fullImageCode_word_bytes before.bus.machine 176 fixed (by decide)
    have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 177)=0x75 := by
      rw [pre.codeSegment];exact (window 2 (by decide)).trans (by decide)
    exact pair.2.trans following
  have queues : final.bus.machine.prefetch.bytes=[0x75] ∧ final.bus.machine.prefetch.nextOffset=178 := by
    rw [prefetch]
    change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (176 : Word))]=[0x75] ∧ (178 : Word)=178
    exact ⟨congrArg (fun byte : Byte => [byte]) high,rfl⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),actual,ip,zero,
    by rw [actual];rfl,by rw [actual];rfl,by rw [actual];rfl,
    common,loaded,words,readyFinal,queues.1,queues.2⟩
end SlispCompiler.Correctness
