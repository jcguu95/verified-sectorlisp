import SlispCompiler.Correctness.FullImageShortBranchExecutionResources
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImagePrintAtomTestBiosEvents

/- Actual queued JNE177, signed F4 displacement and retained C3.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_atom_branch_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=177)
    (queue : before.bus.machine.prefetch.bytes=[0x75]) (cursor : before.bus.machine.prefetch.nextOffset=178)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 179 else 167) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.zero then [0xc3] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.zero then 180 else 167) := by
  have window := fullCompile_print_body_originalWindow (offset:=177) (length:=3) compiled pre.runtimeWrites (Or.inr ⟨by decide,by decide⟩)
  have bytes : FullImageShortBranchBytes 0xf4 .notEqual before.bus.machine 177 := by
    constructor
    · rw [pre.codeSegment];exact (window 0 (by decide)).trans (by decide)
    · rw [pre.codeSegment];exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,readyFinal⟩ :=
    fullImage_short_branch_execution_execution_resources 0xf4 .notEqual true profiles haltProfile waitProfile
      pre data bytes fixed (by decide) entry queue cursor (by intro _;decide) platform ready
  have cpu := fullImage_native_cpu_step_restrict
    (fullImage_short_branch_returned_cpu 0xf4 .notEqual true profiles 177 before bytes entry) core
  have actual : final.bus.machine.arch=fullImageShortBranchArch 0xf4 .notEqual before.bus.machine.arch :=
    arch.trans (fullImage_short_branch_arch _ _ _).symm
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 179 else 167) := by
    rw [actual]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [fullImageShortBranchArch,FullImageShortBranchKind.condition,
        ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
        ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.setIp,zero,entry]
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags := by
    rw [actual];exact ⟨rfl,rfl,rfl,rfl⟩
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 178)=0xc3 := by
    have pair := fullImageCode_word_bytes before.bus.machine 178 fixed (by decide)
    have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 179)=0xc3 := by
      rw [pre.codeSegment];exact (window 2 (by decide)).trans (by decide)
    exact pair.2.trans following
  have consumed : (fullImageShortBranchConsumed true before.bus.machine 177).prefetch.bytes=[0xc3] ∧
      (fullImageShortBranchConsumed true before.bus.machine 177).prefetch.nextOffset=180 := by
    change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (178 : Word))]=[0xc3] ∧ (180 : Word)=180
    exact ⟨congrArg (fun byte : Byte => [byte]) high,rfl⟩
  have queues : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.zero then [0xc3] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.zero then 180 else 167) := by
    rw [prefetch]
    cases zero : before.bus.machine.arch.flags.zero
    · simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,
        zero,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      rw [actual] at ip
      simpa only [zero,Bool.false_eq_true,ite_false] using And.intro (show ([] : List Byte)=[] from rfl) ip
    · simpa only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,
        zero,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] using consumed
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),ip,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2,
    common,loaded,words,readyFinal,queues.1,queues.2⟩
end SlispCompiler.Correctness
