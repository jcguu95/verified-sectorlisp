import SlispCompiler.Correctness.FullImageEqXorBiosEvents
import SlispCompiler.Correctness.FullImageBinaryArgumentsCode

/- Actual queued XOR281 and JNE283, with machine-word-derived branch and queue.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_eq_compare_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=281)
    (platform : environment.platform=OperandBus.ramPlatform)
    (queue : before.bus.machine.prefetch.bytes=[0x31]) (next : before.bus.machine.prefetch.nextOffset=282)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then 285 else 371) ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ^^^ before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.flags.zero=decide (before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then [0xb0] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then 286 else 371) ∧
      FullImageNativeEventReady before final := by
  have window := fullCompile_binaryArguments_originalWindow compiled pre.runtimeWrites (offset:=281) (length:=5) (by decide) (by decide)
  have bytes : FullImageEqXorBytes before.bus.machine 281 := by
    rw [FullImageEqXorBytes,pre.codeSegment];exact ⟨window 0 (by decide),window 1 (by decide)⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨middle,event1,run1,core1,arch1,common1,data1,prefetch1,words1,ready1⟩ :=
    fullImage_eq_xor_execution (auxiliary:=auxiliary) true profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      queue next (by intro _;decide) platform ready
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch := by
    have actual := fullImage_eq_xor_returned_cpu true profiles 281 auxiliary before bytes entry
    rw [fullImage_eq_xor_returned_arch,fullImage_eq_xor_arch] at actual
    rw [arch1];exact actual
  have ip1 : middle.bus.machine.arch.ip=283 := by rw [arch1];change before.bus.machine.arch.ip+2=283;rw [entry];rfl
  have memory1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch1];rfl
  have segments1 : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch1];rfl
  have regs1 (reg : SectorLisp.X86.Reg) (apart : reg≠.ax) : middle.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch1];simp [fullImageEqXorInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
      SectorLisp.X86.wordXorData,SectorLisp.X86.setReg,SectorLisp.X86.setFlags,SectorLisp.X86.setIp,apart]
  have ax1 : middle.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ^^^ before.bus.machine.arch.regs .di := by rw [arch1];rfl
  have zero1 : middle.bus.machine.arch.flags.zero=decide (before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di) := by
    rw [arch1]
    change ((before.bus.machine.arch.regs .ax ^^^ before.bus.machine.arch.regs .di)==(0 : Word))=_
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact BitVec.xor_eq_zero_iff
  have word1 : fullImageFreshTripleWord before.bus.machine 282=0x75f8 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 282+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 283 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low:=window 1 (by decide);have high:=window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 282)=0xf8 at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 283)=0x75 at high
    rw [low,high];rfl
  have queue1 : middle.bus.machine.prefetch.bytes=[0x75] := by rw [prefetch1];change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 282)]=[0x75];rw [word1];rfl
  have next1 : middle.bus.machine.prefetch.nextOffset=284 := by rw [prefetch1];rfl
  have window2 := fullCompile_binaryArguments_originalWindow compiled common1.runtimeWrites (offset:=283) (length:=3) (by decide) (by decide)
  have branch : FullImageShortBranchBytes 86 .notEqual middle.bus.machine 283 := by
    rw [FullImageShortBranchBytes,common1.codeSegment];exact ⟨window2 0 (by decide),window2 1 (by decide)⟩
  have fixed1 : middle.bus.machine.arch.segments .cs=0x2000 := by rw [segments1];exact fixed
  obtain ⟨final,event2,run2,core2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_execution 86 .notEqual true profiles haltProfile waitProfile common1 data1 branch fixed1 (by decide) ip1
      queue1 next1 (by intro _;decide) platform {ready1 with inputs:=rfl}
  have cpu2 : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch := by
    have actual := fullImage_short_branch_returned_cpu 86 .notEqual true profiles 283 middle branch ip1
    rw [fullImage_short_branch_returned_arch,fullImage_short_branch_arch] at actual
    rw [arch2];exact actual
  have frame : final.bus.machine.arch.regs=middle.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=middle.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=middle.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=middle.bus.machine.arch.flags := by
    rw [arch2,←fullImage_short_branch_arch]
    unfold fullImageShortBranchArch ControlFlow.conditionalData
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then 285 else 371) := by
    rw [arch2]
    change (SectorLisp.X86.execute (.branch .notEqual (SectorLisp.X86.signedByte 86)) 2 middle.bus.machine.arch).ip=_
    simp only [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,zero1,SectorLisp.X86.setIp,ip1]
    by_cases same : before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di <;> simp [same,SectorLisp.X86.signedByte]
  have word2 : fullImageFreshTripleWord middle.bus.machine 284=0xb056 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [common1.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 284+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 285 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low:=window2 1 (by decide);have high:=window2 2 (by decide)
    change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 284)=86 at low
    change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 285)=0xb0 at high
    rw [low,high];rfl
  have choice : FullImageShortBranchKind.notEqual.taken middle.bus.machine.arch= !decide (before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di) := by
    change (!middle.bus.machine.arch.flags.zero)=_;rw [zero1]
  have queues : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then [0xb0] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then 286 else 371) := by
    rw [prefetch2,choice]
    by_cases same : before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di
    · simp only [same,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      change [BusAccess.highByte (fullImageFreshTripleWord middle.bus.machine 284)]=[0xb0] ∧ (284 : Word)+2=286
      rw [word2];exact ⟨rfl,rfl⟩
    · simp only [same,decide_false,Bool.not_false,ite_true,ite_false]
      exact ⟨True.intro,by rw [fullImage_short_branch_arch,←arch2,ip];simp [same]⟩
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),SectorLisp.X86.bios_execution_base_steps cpu world,
    ip,(congrFun frame.1 .ax).trans ax1,(congrArg (fun flags : Flags => flags.zero) frame.2.2.2).trans zero1,
    (fun reg apart => (congrFun frame.1 reg).trans (regs1 reg apart)),frame.2.1.trans memory1,frame.2.2.1.trans segments1,
    common2,data2,(fun offset => (words2 offset).trans (words1 offset)),queues.1,queues.2,ready1.trans ready2⟩
end SlispCompiler.Correctness
