import SlispCompiler.Correctness.FullImageBinaryTailMovEvents
import SlispCompiler.Correctness.FullImageBinarySecondLodsBiosEvents
import SlispCompiler.Correctness.FullImageAssocMovResources

/- Actual276 MOV,278 LODSW and279 JE retain both current source arguments.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_binary_arguments_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment arguments first tail second rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,tail))
    (secondCell : AssemblyLisp.fetch semantic.eval tail=some (second,rest))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (firstWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first)
    (entry : before.bus.machine.arch.ip=276)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 240 else 281) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr second ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail+2 ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next second ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.zero then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.zero then 240 else 282) ∧
      FullImageNativeEventReady before final := by
  let middle1 := fullImageBinaryTailMovReturned profiles before
  obtain ⟨run1,core1,arch1⟩ := fullCompile_binary_tail_mov_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have a1 : middle1.bus.machine.arch=fullImageAssocMovArch true before.bus.machine.arch := rfl
  have common1 : FullImageCallPre image semantic middle1.bus.machine.arch limit reserve localEnvironment := fullImage_assoc_mov_resources true pre
  have frame1 : middle1.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle1.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ middle1.bus.machine.arch.flags=before.bus.machine.arch.flags := ⟨rfl,rfl,rfl⟩
  have data1 : DataBytesLoaded image middle1.bus.machine.arch := by intro i byte member;rw [frame1.1];exact data i byte member
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle1.bus.machine.arch := by rw [arch1];exact fullCompile_binary_tail_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have ip1 : middle1.bus.machine.arch.ip=278 := by change before.bus.machine.arch.ip+2=278;rw [entry];rfl
  have quiet1 := fullImage_binary_tail_mov_quiet profiles before entry quiet
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have tailWord : middle1.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail := by
    change SectorLisp.X86.read16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .bx+before.bus.machine.arch.regs .si+0))=_
    rw [pre.bx,argumentWord];simpa [SectorLisp.X86.loadWord,BitVec.add_comm] using fields.2.2
  obtain ⟨run2,cpu2,core2,arch2,common2,data2,words2,quiet2⟩ :=
    fullCompile_binary_second_lods_bios_events profiles haltProfile waitProfile compiled common1 data1 ip1 platform {quiet1 with inputs:=rfl}
  let middle2 := fullImagePairlisLodsReturned profiles middle1
  have flags2 : middle2.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch2];exact frame1.2.2
  have fields2 := SectorLisp.X86.assembly_fetch_words common1.representation.runtime.evaluation secondCell
  have ax2 : middle2.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr second := by
    rw [arch2];change SectorLisp.X86.loadWord middle1.bus.machine.arch .ds (middle1.bus.machine.arch.regs .si)=_
    rw [tailWord];exact fields2.2.1
  have si2 : middle2.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail+2 := by
    rw [arch2];change middle1.bus.machine.arch.regs .si+SectorLisp.X86.stringDelta middle1.bus.machine.arch 2=_
    simp only [SectorLisp.X86.stringDelta,common1.direction,Bool.false_eq_true,ite_false];rw [tailWord];rfl
  have window := fullCompile_binaryArguments_originalWindow compiled common2.runtimeWrites (offset:=279) (length:=3) (by decide) (by decide)
  have bytes : FullImageShortBranchBytes 215 .equal middle2.bus.machine 279 := by rw [FullImageShortBranchBytes,common2.codeSegment];exact ⟨window 0 (by decide),window 1 (by decide)⟩
  have fixed : middle2.bus.machine.arch.segments .cs=0x2000 := by rw [common2.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event3,run3,core3,arch3,common3,data3,prefetch3,words3,ready3⟩ :=
    fullImage_short_branch_execution 215 .equal true profiles haltProfile waitProfile common2 data2 bytes fixed (by decide) quiet2.entry
      quiet2.queue quiet2.cursor (by intro h;decide) platform {quiet2.toNativeReady with inputs:=rfl}
  have cpu3 : SectorLisp.X86.RuntimeCore.Step middle2.bus.machine.arch final.bus.machine.arch := by
    have actual := fullImage_short_branch_returned_cpu 215 .equal true profiles 279 middle2 bytes quiet2.entry
    rw [fullImage_short_branch_returned_arch,fullImage_short_branch_arch] at actual
    rw [arch3];exact actual
  have branchFrame : final.bus.machine.arch.regs=middle2.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=middle2.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=middle2.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=middle2.bus.machine.arch.flags := by
    have pure (st : ArchitecturalState) :
        (SectorLisp.X86.RuntimeCore.execute false (FullImageShortBranchKind.equal.coreInstruction 215) 2 st).regs=st.regs ∧
        (SectorLisp.X86.RuntimeCore.execute false (FullImageShortBranchKind.equal.coreInstruction 215) 2 st).memory=st.memory ∧
        (SectorLisp.X86.RuntimeCore.execute false (FullImageShortBranchKind.equal.coreInstruction 215) 2 st).segments=st.segments ∧
        (SectorLisp.X86.RuntimeCore.execute false (FullImageShortBranchKind.equal.coreInstruction 215) 2 st).flags=st.flags := by
      cases flag : st.flags.zero <;>
        simp [SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
          FullImageShortBranchKind.coreInstruction,FullImageShortBranchKind.coreCondition,
          SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,flag]
    rw [arch3];exact pure _
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 240 else 281) := by
    have entry2 : middle2.bus.machine.arch.ip=279 := quiet2.entry
    rw [arch3]
    change (SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 215)) 2 middle2.bus.machine.arch).ip=_
    cases flag : before.bus.machine.arch.flags.zero <;>
      simp [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,flags2,entry2,SectorLisp.X86.setIp,SectorLisp.X86.signedByte,flag]
  have word : fullImageFreshTripleWord middle2.bus.machine 280=0x31d7 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [common2.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 280+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 281 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change middle2.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 280)=0xd7 at low
    change middle2.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 281)=0x31 at high
    rw [low,high];rfl
  have choice : FullImageShortBranchKind.taken .equal middle2.bus.machine.arch=before.bus.machine.arch.flags.zero := by
    change middle2.bus.machine.arch.flags.zero=_;rw [flags2]
  have queues : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.zero then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.flags.zero then 240 else 282) := by
    rw [prefetch3,choice]
    cases flag : before.bus.machine.arch.flags.zero
    · change [BusAccess.highByte (fullImageFreshTripleWord middle2.bus.machine 280)]=[0x31] ∧ (280 : Word)+2=282
      rw [word];exact ⟨rfl,rfl⟩
    · change ([] : List Byte)=[] ∧ (fullImageShortBranchArch 215 .equal middle2.bus.machine.arch).ip=240
      exact ⟨rfl,by rw [fullImage_short_branch_arch,←arch3,ip,flag];rfl⟩
  have regFrame (reg : SectorLisp.X86.Reg) (ax : reg≠.ax) (si : reg≠.si) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [branchFrame.1,arch2];simp [SectorLisp.X86.pairlisArgument,SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,
      SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.lodswData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,ax,si]
    change (fullImageAssocMovArch true before.bus.machine.arch).regs reg=_
    simp [fullImageAssocMovArch,fullImageAssocMovReg,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,si]
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [branchFrame.2.1,arch2];exact frame1.1
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [branchFrame.2.2.1,arch2];exact frame1.2.1
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.succ cpu3 (.zero _)))
  exact ⟨final,_,.next run1 (.next run2 (.next run3 (.refl _))),cpu,.succ core1 (.succ core2 (.succ core3 (.zero _))),
    SectorLisp.X86.bios_execution_base_steps cpu world,ip,(regFrame .di (by decide) (by decide)).trans firstWord,
    (congrFun branchFrame.1 .ax).trans ax2,(congrFun branchFrame.1 .si).trans si2,fields.1.1,fields2.1.1,
    branchFrame.2.2.2.trans flags2,memory,segments,regFrame,common3,data3,
    (fun offset => (words3 offset).trans ((words2 offset).trans (fullImage_assoc_mov_caller_word true before.bus.machine.arch offset))),
    queues.1,queues.2,quiet1.toNativeReady.trans (quiet2.toNativeReady.trans ready3)⟩
end SlispCompiler.Correctness
