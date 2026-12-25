import SlispCompiler.Correctness.FullImageEvlisTestBiosEvents
import SlispCompiler.Correctness.FullImageRelPlus22BranchBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Both actual dispatch branches, including odd223's real queued74 at225.
No successful child execution is an input. -/
theorem fullCompile_evlis_dispatch2_queued_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.evlisDispatch auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .di=0 then 249 else 227) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      (before.bus.machine.arch.regs .di=0 → FullImageGcRecursiveEventQuiet before final) ∧
      (before.bus.machine.arch.regs .di≠0 → FullImagePairlisQueuedQuiet before final 0xff 227 228) := by
  obtain ⟨middle,headEvent,headRun,headCore,headBios,headArch,headIP,headZero,headRegs,headCommon,headData,headWords,headQuiet⟩ :=
    fullCompile_evlis_test_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre data entry platform quiet
  have window := fullCompile_evlisDispatch_originalWindow compiled headCommon.runtimeWrites
  have bytes : FullImageRelPlus22BranchBytes .equal middle.bus.machine 225 := by
    constructor <;> rw [headCommon.codeSegment]
    · exact window 2 (by decide)
    · exact window 3 (by decide)
  have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [headCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,tailEvent,tailRun,tailCore,tailBios,tailArch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_rel_plus22_branch_bios_execution .equal true biosWorld profiles haltProfile waitProfile headCommon headData bytes
      fixed (by decide) headIP headQuiet.queue headQuiet.cursor (by intro _;decide) platform {headQuiet.toNativeReady with inputs:=rfl}
  have same : final.bus.machine.arch=SectorLisp.X86.evlisDispatch auxiliary before.bus.machine.arch := by rw [tailArch,headArch];rfl
  have zero := SectorLisp.X86.evlis_test_zero auxiliary before.bus.machine.arch
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .di=0 then 249 else 227) := by
    rw [same,SectorLisp.X86.evlis_dispatch_ip auxiliary entry]
    by_cases nil : before.bus.machine.arch.regs .di=0
    · rw [if_pos nil,show (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch).flags.zero=true from zero.mpr nil];rfl
    · have notZero : (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch).flags.zero=false := Bool.eq_false_iff.mpr (by intro h;exact nil (zero.mp h))
      rw [if_neg nil,notZero];rfl
  have regs : final.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [same];exact (SectorLisp.X86.evlis_dispatch_frame auxiliary _).registers
  have allWords (offset : Word) := (words offset).trans (headWords offset)
  have finalReady : FullImageNativeEventReady before final := headQuiet.toNativeReady.trans ready
  have nilQuiet (nil : before.bus.machine.arch.regs .di=0) : FullImageGcRecursiveEventQuiet before final := by
    have taken : FullImageRelPlus22BranchKind.taken .equal middle.bus.machine.arch=true := headZero.mpr nil
    have empty : final.bus.machine.prefetch.bytes=[] := by rw [prefetch,taken];rfl
    have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by rw [prefetch,taken,tailArch];simp only [↓reduceIte];rw [fullImage_rel_plus22_branch_arch]
    exact finalReady.fresh empty cursor
  have nonNilQuiet (nonNil : before.bus.machine.arch.regs .di≠0) : FullImagePairlisQueuedQuiet before final 0xff 227 228 := by
    have taken : FullImageRelPlus22BranchKind.taken .equal middle.bus.machine.arch=false :=
      Bool.eq_false_iff.mpr (by intro h;exact nonNil (headZero.mp h))
    have prelude := fullCompile_evlisPrelude_originalWindow compiled headCommon.runtimeWrites
    have word : fullImageFreshTripleWord middle.bus.machine 226=0xff16 := by
      unfold fullImageFreshTripleWord SectorLisp.X86.read16
      rw [headCommon.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 226+1=
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 227 by
          rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
      have low := window 3 (by decide);have high := prelude 0 (by decide)
      change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 226)=22 at low
      change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 227)=0xff at high
      rw [low,high];rfl
    have queue : final.bus.machine.prefetch.bytes=[0xff] := by
      rw [prefetch,taken]
      change (fullImageGcPairConsumed middle.bus.machine 226 (fullImageFreshTripleWord middle.bus.machine 226)).prefetch.bytes=[0xff]
      rw [word];rfl
    have cursor : final.bus.machine.prefetch.nextOffset=228 := by rw [prefetch,taken];rfl
    have target : final.bus.machine.arch.ip=227 := by rw [ip,if_neg nonNil]
    exact finalReady.queued queue cursor target
  have bios : SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,_,RunControl.steps_trans (.next headRun (.refl _)) (.next tailRun (.refl _)),
    .succ headCore (.succ tailCore (.zero _)),bios,same,ip,regs,common,loaded,allWords,finalReady,nilQuiet,nonNilQuiet⟩
end SlispCompiler.Correctness
