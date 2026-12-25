import SlispCompiler.Correctness.FullImageAtomTestBiosEvents
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents

/- Actual ATOM TEST/JNS, all DI words and both real branch outcomes.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_atom_test_branch_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=367)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.atomTail2 auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) then 371 else 285) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=(if decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) then [0x31] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) then 372 else 285) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨middle,event1,run1,core1,bios1,arch1,ip1,sign1,regs1,common1,data1,words1,quiet1⟩ :=
    fullCompile_atom_test_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry platform quiet
  obtain ⟨testBytes,branchBytes,_,_,_,_,_⟩ := fullCompile_atom_tail_bytes compiled common1.runtimeWrites common1.codeSegment
  have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [common1.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event2,run2,core2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_execution 170 .notSign true profiles haltProfile waitProfile common1 data1 branchBytes fixed
      (by decide) ip1 quiet1.queue quiet1.cursor (by intro _;decide) platform {quiet1.toNativeReady with inputs:=rfl}
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch :=
    fullImage_native_cpu_step_restrict (fullImage_native_test_di_returned_cpu false profiles 367 auxiliary before
      (fullCompile_atom_tail_bytes compiled pre.runtimeWrites pre.codeSegment).1 entry) core1
  have cpu2 : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch :=
    fullImage_native_cpu_step_restrict (fullImage_short_branch_returned_cpu 170 .notSign true profiles 369 middle branchBytes ip1) core2
  have arch : final.bus.machine.arch=SectorLisp.X86.atomTail2 auxiliary before.bus.machine.arch := by rw [arch2,arch1];rfl
  have sign : middle.bus.machine.arch.flags.sign=decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) := sign1
  have ip : final.bus.machine.arch.ip=(if decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) then 371 else 285) := by
    rw [arch2]
    change (SectorLisp.X86.execute (.branch .notSign (SectorLisp.X86.signedByte 170)) 2 middle.bus.machine.arch).ip=_
    simp only [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,ip1,sign,SectorLisp.X86.setIp]
    cases choice : decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) <;> rfl
  have middleFrame : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch1];exact ⟨rfl,rfl⟩
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments := by
    rw [arch2]
    change (SectorLisp.X86.execute (.branch .notSign (SectorLisp.X86.signedByte 170)) 2 middle.bus.machine.arch).regs=_ ∧
      (SectorLisp.X86.execute (.branch .notSign (SectorLisp.X86.signedByte 170)) 2 middle.bus.machine.arch).memory=_ ∧
      (SectorLisp.X86.execute (.branch .notSign (SectorLisp.X86.signedByte 170)) 2 middle.bus.machine.arch).segments=_
    cases branch : SectorLisp.X86.conditionHolds middle.bus.machine.arch.flags .notSign <;>
      simp only [SectorLisp.X86.execute,branch,Bool.false_eq_true,ite_false,ite_true,SectorLisp.X86.setIp] <;>
      exact ⟨regs1,middleFrame⟩
  have window := fullCompile_atomTail_originalWindow compiled common1.runtimeWrites (offset:=367) (length:=7) (by decide)
  have word : fullImageFreshTripleWord middle.bus.machine 370=0x31aa := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [common1.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 370+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 371 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 3 (by decide);have high := window 4 (by decide)
    change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 370)=0xaa at low
    change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 371)=0x31 at high
    rw [low,high];rfl
  have consumed : (fullImageShortBranchConsumed true middle.bus.machine 369).prefetch={bytes:=[0x31],nextOffset:=372} := by
    change (fullImageGcPairConsumed middle.bus.machine 370 (fullImageFreshTripleWord middle.bus.machine 370)).prefetch=_
    rw [word];rfl
  have queue : final.bus.machine.prefetch.bytes=(if decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) then [0x31] else []) := by
    rw [prefetch2]
    simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,sign,consumed]
    cases choice : decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) <;> rfl
  have cursor : final.bus.machine.prefetch.nextOffset=(if decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat) then 372 else 285) := by
    rw [prefetch2]
    simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,sign,consumed]
    cases choice : decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat)
    · change (fullImageShortBranchArch 170 .notSign middle.bus.machine.arch).ip=285
      rw [fullImage_short_branch_arch]
      have actual := ip
      rw [arch2,choice] at actual
      exact actual
    · rfl
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,ip,frame.1,frame.2.1,frame.2.2,common2,data2,queue,cursor,
    fun offset => (words2 offset).trans (words1 offset),quiet1.toNativeReady.trans ready2⟩

end SlispCompiler.Correctness
