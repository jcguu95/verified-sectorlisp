import SlispCompiler.Correctness.FullImageCmpAlBiosEvents
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SectorLisp.X86.PutCharDispatch

/- Actual CMP153/JE155: source non-CR condition, true retained92/cursor158.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_put_char_compare_zero (st : SectorLisp.X86.State) :
    (SectorLisp.X86.putCharCompare st).flags.zero=true ↔ SectorLisp.X86.readByteReg st .al=BitVec.ofNat 8 13 := by
  change ((SectorLisp.X86.readByteReg st .al-BitVec.ofNat 8 13)==0)=true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have bound := (SectorLisp.X86.readByteReg st .al).isLt
    simp only [BitVec.toNat_sub,show (BitVec.ofNat 8 13).toNat=13 by decide,show (0 : Byte).toNat=0 by decide] at numeric ⊢
    omega
  · intro equal;rw [equal];decide

theorem fullCompile_put_char_dispatch_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=153)
    (notCr : SectorLisp.X86.readByteReg before.bus.machine.arch .al≠BitVec.ofNat 8 13)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.putCharDispatch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=157 ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧ final.bus.machine.prefetch.bytes=[0x92] ∧ final.bus.machine.prefetch.nextOffset=158 := by
  have window := fullCompile_print_body_originalWindow (offset:=153) (length:=5) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes1 : FullImageCmpAlBytes 13 before.bus.machine 153 := by constructor <;> rw [pre.codeSegment];exact window 0 (by decide);exact window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨middle,event1,run1,core1,arch1,common1,data1,prefetch1,words1,ready1⟩ :=
    fullImage_cmp_al_execution false profiles haltProfile waitProfile pre data bytes1 fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cmp : middle.bus.machine.arch=SectorLisp.X86.putCharCompare before.bus.machine.arch := arch1
  have ip1 : middle.bus.machine.arch.ip=155 := by rw [cmp];change before.bus.machine.arch.ip+2=155;rw [entry];rfl
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ middle.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ middle.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [cmp];exact ⟨rfl,rfl,rfl⟩
  have word1 : fullImageFreshTripleWord before.bus.machine 154=0x740d := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 154+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 155 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 154)=0x0d at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 155)=0x74 at high
    rw [low,high];rfl
  have queue1 : middle.bus.machine.prefetch.bytes=[0x74] := by
    rw [prefetch1];change (fullImageGcPairConsumed before.bus.machine 154 (fullImageFreshTripleWord before.bus.machine 154)).prefetch.bytes=[0x74]
    rw [word1];rfl
  have cursor1 : middle.bus.machine.prefetch.nextOffset=156 := by rw [prefetch1];rfl
  have zero1 : middle.bus.machine.arch.flags.zero=false := by
    rw [cmp];cases flag : (SectorLisp.X86.putCharCompare before.bus.machine.arch).flags.zero
    · rfl
    · exact False.elim (notCr ((fullImage_put_char_compare_zero _).mp flag))
  have bytes2 : FullImageShortBranchBytes 246 .equal middle.bus.machine 155 := by
    constructor <;> rw [frame1.1,frame1.2.1,pre.codeSegment]
    · exact window 2 (by decide)
    · exact window 3 (by decide)
  have fixed1 : middle.bus.machine.arch.segments .cs=0x2000 := by rw [frame1.2.1];exact fixed
  obtain ⟨final,event2,run2,core2,bios2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_bios_execution 246 .equal true world profiles haltProfile waitProfile common1 data1 bytes2 fixed1 (by decide) ip1
      queue1 cursor1 (by simp) platform {ready1 with inputs:=rfl}
  have branch : final.bus.machine.arch=fullImageShortBranchArch 246 .equal middle.bus.machine.arch := arch2.trans (fullImage_short_branch_arch _ _ _).symm
  have canonical : final.bus.machine.arch=SectorLisp.X86.putCharDispatch before.bus.machine.arch := by rw [arch2,cmp];rfl
  have ip : final.bus.machine.arch.ip=157 := by rw [branch];change (if middle.bus.machine.arch.flags.zero then middle.bus.machine.arch.ip+2+_ else middle.bus.machine.arch.ip+2)=157;rw [zero1,ip1];rfl
  have frame2 : final.bus.machine.arch.regs=middle.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=middle.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=middle.bus.machine.arch.segments := by rw [branch];exact ⟨rfl,rfl,rfl⟩
  have word2 : fullImageFreshTripleWord middle.bus.machine 156=0x92f6 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [frame1.1,frame1.2.1,pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 156+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 157 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 3 (by decide);have high := window 4 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 156)=0xf6 at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 157)=0x92 at high
    rw [low,high];rfl
  have queue2 : final.bus.machine.prefetch.bytes=[0x92] := by
    rw [prefetch2];simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,zero1,Bool.false_eq_true,ite_false]
    change (fullImageGcPairConsumed middle.bus.machine 156 (fullImageFreshTripleWord middle.bus.machine 156)).prefetch.bytes=[0x92]
    rw [word2];rfl
  have cursor2 : final.bus.machine.prefetch.nextOffset=158 := by
    rw [prefetch2];simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,zero1,Bool.false_eq_true,ite_false];rfl
  have cpu1 := fullImage_native_cpu_step_restrict (fullImage_cmp_al_returned_cpu 13 false profiles 153 before bytes1 entry) core1
  have cpu2 := fullImage_native_cpu_step_restrict (fullImage_short_branch_returned_cpu 246 .equal true profiles 155 middle bytes2 ip1) core2
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),SectorLisp.X86.bios_execution_base_steps cpu world,
    canonical,ip,frame2.1.trans frame1.2.2,frame2.2.1.trans frame1.1,frame2.2.2.trans frame1.2.1,
    by rw [branch,cmp];rfl,common2,data2,fun offset => (words2 offset).trans (words1 offset),ready1.trans ready2,queue2,cursor2⟩

end SlispCompiler.Correctness
