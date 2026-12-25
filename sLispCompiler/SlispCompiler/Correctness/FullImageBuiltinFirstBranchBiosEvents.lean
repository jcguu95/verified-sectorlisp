import SlispCompiler.Correctness.FullImageBuiltinFirstMovEvents
import SlispCompiler.Correctness.FullImageAssocMovResources

/- Actual256 current first-argument read and258 JE107, independent of chosen branch history.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 262144

def fullImageBuiltinFirstBranchArch (st : SectorLisp.X86.State) : SectorLisp.X86.State :=
  SectorLisp.X86.RuntimeCore.execute false (SectorLisp.X86.builtinSiteInstruction .atomBranch) 2
    (SectorLisp.X86.RuntimeCore.execute false (SectorLisp.X86.builtinSiteInstruction .first) 2 st)

theorem fullCompile_builtin_first_branch_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment arguments first rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=256)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageBuiltinFirstBranchArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 367 else 260) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageBuiltinFirstMovReturned profiles before
  obtain ⟨run1,core1,arch1⟩ := fullCompile_builtin_first_mov_events profiles haltProfile waitProfile compiled pre.runtimeWrites
    pre.codeSegment platform entry quiet
  have common1 : FullImageCallPre image semantic middle.bus.machine.arch limit reserve localEnvironment := by
    change FullImageCallPre image semantic (fullImageAssocMovArch false before.bus.machine.arch) limit reserve localEnvironment
    exact fullImage_assoc_mov_resources false pre
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ middle.bus.machine.arch.flags=before.bus.machine.arch.flags := ⟨rfl,rfl,rfl⟩
  have data1 : DataBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [frame1.1];exact data i byte member
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch := by
    rw [arch1];exact fullCompile_builtin_first_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have ip1 : middle.bus.machine.arch.ip=258 := by change before.bus.machine.arch.ip+2=258;rw [entry];rfl
  have quiet1 := fullImage_builtin_first_mov_quiet profiles before entry quiet
  obtain ⟨byte0,byte1,branchBytes⟩ := fullCompile_builtin_first_branch_bytes compiled common1.runtimeWrites common1.codeSegment
  have fixed1 : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [common1.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event2,run2,core2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_execution 107 .equal false profiles haltProfile waitProfile common1 data1 branchBytes fixed1
      (by decide) ip1 quiet1.queue (by change middle.bus.machine.prefetch.nextOffset=258;exact quiet1.cursor.trans ip1)
      (by intro impossible;cases impossible) platform {quiet1.toNativeReady with inputs:=rfl}
  have cpu2 : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch := by
    have actual := fullImage_short_branch_returned_cpu 107 .equal false profiles 258 middle branchBytes ip1
    rw [fullImage_short_branch_returned_arch,fullImage_short_branch_arch] at actual
    rw [arch2];exact actual
  have arch : final.bus.machine.arch=fullImageBuiltinFirstBranchArch before.bus.machine.arch := by rw [arch2,arch1];rfl
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 367 else 260) := by
    rw [arch2]
    change (SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 107)) 2 middle.bus.machine.arch).ip=_
    simp only [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,frame1.2.2,ip1,SectorLisp.X86.setIp]
    split <;> rfl
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have firstWord : middle.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first := by
    change SectorLisp.X86.read16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .si+0))=_
    rw [argumentWord]
    simpa [SectorLisp.X86.loadWord] using fields.2.1
  have finalWord : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first := by
    rw [arch2];change (SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 107)) 2 middle.bus.machine.arch).regs .di=_
    simp only [SectorLisp.X86.execute]
    split <;> exact firstWord
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by
    rw [arch2];change (SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 107)) 2 middle.bus.machine.arch).flags=_
    simp only [SectorLisp.X86.execute]
    split <;> exact frame1.2.2
  have fresh : final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch2]
    cases choice : FullImageShortBranchKind.taken .equal middle.bus.machine.arch
    · simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition] at choice
      rw [arch2,← fullImage_short_branch_arch]
      simp [Bool.false_eq_true,fullImageShortBranchConsumed,fullImageFreshTwoConsumed,fullImageShortBranchArch,
        FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionalData,
        ControlFlow.branchTaken,ControlFlow.nextIP,SectorLisp.X86.setIp,ip1,choice]
    · simp only [ite_true]
      exact ⟨trivial,by rw [arch2,← fullImage_short_branch_arch]⟩
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,ip,finalWord,fields.1.1,flags,common2,data2,
    fun offset => (words2 offset).trans (fullImage_assoc_mov_caller_word false before.bus.machine.arch offset),
    (quiet1.toNativeReady.trans ready2).fresh fresh.1 fresh.2⟩
end SlispCompiler.Correctness
