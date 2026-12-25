import SlispCompiler.Correctness.FullImageBuiltinLimitResolveCode

/- Actual CMP AX,50 and JA+73 for every word, retaining source and caller resources.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_builtin_limit_returned_cpu (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (bytes : FullImageNativeCmpAxBytes before.bus.machine 251 50)
    (entry : before.bus.machine.arch.ip=251) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageNativeCmpAxReturned false profiles 251 50 before).bus.machine.arch := by
  rw [fullImage_native_cmp_ax_returned_arch,fullImage_native_cmp_ax_arch]
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 3=[0x3d,50,0] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 3=[0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    simp only [show (251 : Word)+BitVec.ofNat 16 0=BitVec.ofNat 16 251 by rfl,
      show (251 : Word)+BitVec.ofNat 16 1=BitVec.ofNat 16 (251+1) by rfl,
      show (251 : Word)+BitVec.ofNat 16 2=BitVec.ofNat 16 (251+2) by rfl,byte0,byte1,byte2]
    rfl
  have decoded := fullImage_native_cmp_ax_core_decode (50 : Word) ((SectorLisp.X86.fetch before.bus.machine.arch).drop 3)
  change SectorLisp.X86.ArchitectureCore.decode ([0x3d,50,0]++_)=_ at decoded
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

/-- No chosen branch, successful prefix or expected successor is an input.
Both low builtin256 and symbolic resolve329 start with the same exact budget. -/
theorem fullCompile_builtin_limit_resolve_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=251)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.builtinHeader2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.conditionHolds
        (SectorLisp.X86.builtinHeader1 before.bus.machine.arch).flags .above then 329 else 256) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨cmpBytes,branchBytes⟩ := fullCompile_builtin_limit_resolve_bytes compiled pre.runtimeWrites pre.codeSegment
  obtain ⟨middle,event1,run1,core1,arch1,common1,data1,prefetch1,words1,ready1⟩ :=
    fullImage_native_cmp_ax_execution false profiles haltProfile waitProfile pre data cmpBytes fixed (by decide)
      entry quiet.queue (by change before.bus.machine.prefetch.nextOffset=251;exact quiet.cursor.trans entry)
      (by intro impossible;cases impossible) platform quiet.toNativeReady
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch := by
    have actual := fullImage_builtin_limit_returned_cpu profiles before cmpBytes entry
    rw [fullImage_native_cmp_ax_returned_arch,fullImage_native_cmp_ax_arch] at actual
    rw [arch1];exact actual
  have ip1 : middle.bus.machine.arch.ip=254 := by
    rw [arch1];change before.bus.machine.arch.ip+3=254;rw [entry];rfl
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch1];exact ⟨rfl,rfl⟩
  have middleBytes : FullImageShortBranchBytes 73 .above middle.bus.machine 254 := by
    unfold FullImageShortBranchBytes at *;rw [frame1.1,frame1.2];exact branchBytes
  have fixed1 : middle.bus.machine.arch.segments .cs=0x2000 := by rw [frame1.2];exact fixed
  have nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (251+3)))=0x77 := branchBytes.1
  have natural := fullImage_native_cmp_ax_fresh_queue before.bus.machine 251 0x77 fixed (by decide) nextByte
  have queue1 : middle.bus.machine.prefetch.bytes=[] := by rw [prefetch1];simpa using natural.1
  have cursor1 : middle.bus.machine.prefetch.nextOffset=254 := by rw [prefetch1];simpa using natural.2
  obtain ⟨final,event2,run2,core2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_execution 73 .above false profiles haltProfile waitProfile common1 data1 middleBytes fixed1
      (by decide) ip1 queue1 cursor1 (by intro impossible;cases impossible) platform {ready1 with inputs:=rfl}
  have cpu2 : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch := by
    have actual := fullImage_short_branch_returned_cpu 73 .above false profiles 254 middle middleBytes ip1
    rw [fullImage_short_branch_returned_arch,fullImage_short_branch_arch] at actual
    rw [arch2];exact actual
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  have arch : final.bus.machine.arch=SectorLisp.X86.builtinHeader2 before.bus.machine.arch := by rw [arch2,arch1];rfl
  have ip : final.bus.machine.arch.ip=(if SectorLisp.X86.conditionHolds (SectorLisp.X86.builtinHeader1 before.bus.machine.arch).flags .above then 329 else 256) := by
    rw [arch2]
    change (SectorLisp.X86.execute (.branch .above (SectorLisp.X86.signedByte 73)) 2 middle.bus.machine.arch).ip=_
    have first : middle.bus.machine.arch=SectorLisp.X86.builtinHeader1 before.bus.machine.arch := arch1
    simp only [SectorLisp.X86.execute,ip1,SectorLisp.X86.setIp]
    rw [first]
    split <;> rfl
  have fresh : final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch2]
    cases choice : FullImageShortBranchKind.taken .above middle.bus.machine.arch
    · simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition] at choice
      rw [arch2,← fullImage_short_branch_arch]
      simp [Bool.false_eq_true,ite_false,fullImageShortBranchConsumed,
        fullImageFreshTwoConsumed,fullImageShortBranchArch,FullImageShortBranchKind.taken,
        FullImageShortBranchKind.condition,ControlFlow.conditionalData,ControlFlow.branchTaken,
        ControlFlow.nextIP,SectorLisp.X86.setIp,ip1,choice]
    · simp only [ite_true]
      exact ⟨trivial,by rw [arch2,← fullImage_short_branch_arch]⟩
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,ip,common2,data2,
    fun offset => (words2 offset).trans (words1 offset), (ready1.trans ready2).fresh fresh.1 fresh.2⟩
end SlispCompiler.Correctness
