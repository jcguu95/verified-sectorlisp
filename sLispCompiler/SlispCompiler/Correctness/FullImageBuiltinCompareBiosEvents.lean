import SlispCompiler.Correctness.FullImageBuiltinCompareCode

/- Actual byte CMP and conditional branch at all four compiler builtin sites, retaining source and caller resources.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Both outcomes of each actual byte comparison construct the same two-step
event/Core/BIOS execution; no branch or successor is supplied as a premise. -/
theorem fullCompile_builtin_compare_bios_events
    (row : FullImageBuiltinCompareSite)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 row.site)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=row.arch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if row.kind.taken (row.cmpArch before.bus.machine.arch) then row.target else BitVec.ofNat 16 (row.site+4)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨cmpBytes,branchBytes⟩ := fullCompile_builtin_compare_bytes row compiled pre.runtimeWrites pre.codeSegment
  obtain ⟨middle,event1,run1,core1,arch1,common1,data1,prefetch1,words1,ready1⟩ :=
    fullImage_cmp_al_execution (immediate:=row.immediate) false profiles haltProfile waitProfile pre data cmpBytes fixed (by have b:=row.bounds;omega)
      entry quiet.queue (by change before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 row.site;exact quiet.cursor.trans entry)
      (by intro impossible;cases impossible) platform quiet.toNativeReady
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch := by
    have actual := fullImage_cmp_al_returned_cpu row.immediate false profiles row.site before cmpBytes entry
    rw [fullImage_cmp_al_returned_arch,fullImage_cmp_al_arch] at actual
    rw [arch1];exact actual
  have ip1 : middle.bus.machine.arch.ip=BitVec.ofNat 16 (row.site+2) := by
    rw [arch1];change before.bus.machine.arch.ip+2=BitVec.ofNat 16 (row.site+2);rw [entry];exact BitVec.ofNat_add_ofNat row.site 2
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch1];exact ⟨rfl,rfl⟩
  have middleBytes : FullImageShortBranchBytes row.displacement row.kind middle.bus.machine (row.site+2) := by
    unfold FullImageShortBranchBytes at *;rw [frame1.1,frame1.2];exact branchBytes
  have fixed1 : middle.bus.machine.arch.segments .cs=0x2000 := by rw [frame1.2];exact fixed
  have queue1 : middle.bus.machine.prefetch.bytes=[] := by
    rw [prefetch1]
    simp [fullImageCmpAlConsumed,row.even.1,fullImageFreshTwoConsumed]
  have cursor1 : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (row.site+2) := by
    rw [prefetch1]
    simp only [fullImageCmpAlConsumed,Bool.false_eq_true,ite_false,row.even.1,ite_true,fullImageFreshTwoConsumed]
    exact BitVec.ofNat_add_ofNat row.site 2
  obtain ⟨final,event2,run2,core2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_execution row.displacement row.kind false profiles haltProfile waitProfile common1 data1 middleBytes fixed1
      (by have b:=row.bounds;omega) ip1 queue1 cursor1 (by intro impossible;cases impossible) platform {ready1 with inputs:=rfl}
  have cpu2 : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch := by
    have actual := fullImage_short_branch_returned_cpu row.displacement row.kind false profiles (row.site+2) middle middleBytes ip1
    rw [fullImage_short_branch_returned_arch,fullImage_short_branch_arch] at actual
    rw [arch2];exact actual
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  have arch : final.bus.machine.arch=row.arch before.bus.machine.arch := by rw [arch2,arch1];rfl
  have ip : final.bus.machine.arch.ip=(if row.kind.taken (row.cmpArch before.bus.machine.arch) then row.target else BitVec.ofNat 16 (row.site+4)) := by
    rw [arch2,←fullImage_short_branch_arch]
    have first : middle.bus.machine.arch=row.cmpArch before.bus.machine.arch := arch1
    change (if row.kind.taken middle.bus.machine.arch then
      middle.bus.machine.arch.ip+2+ControlFlow.signedDisplacement row.displacement else middle.bus.machine.arch.ip+2)=_
    rw [ip1,first]
    cases choice : row.kind.taken (row.cmpArch before.bus.machine.arch)
    all_goals simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals cases row <;> rfl
  have fresh : final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch2]
    cases choice : FullImageShortBranchKind.taken row.kind middle.bus.machine.arch
    · simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition] at choice
      rw [arch2,← fullImage_short_branch_arch]
      simp [Bool.false_eq_true,fullImageShortBranchConsumed,row.even.2,
        fullImageFreshTwoConsumed,fullImageShortBranchArch,
        FullImageShortBranchKind.condition,ControlFlow.conditionalData,ControlFlow.branchTaken,
        ControlFlow.nextIP,SectorLisp.X86.setIp,ip1,choice]
    · simp only [ite_true]
      exact ⟨trivial,by rw [arch2,← fullImage_short_branch_arch]⟩
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,ip,common2,data2,
    fun offset => (words2 offset).trans (words1 offset), (ready1.trans ready2).fresh fresh.1 fresh.2⟩
end SlispCompiler.Correctness
