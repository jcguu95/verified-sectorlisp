import SlispCompiler.Correctness.FullImagePrintExchangeBiosEvents
import SlispCompiler.Correctness.FullImagePrintTestBiosEvents
import SectorLisp.X86.PrintArgumentsDispatch

/- Actual argument-marker branch, with both paths and the real retained B0.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_test_branch_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=161)
    (queueBefore : before.bus.machine.prefetch.bytes=[0x85]) (cursorBefore : before.bus.machine.prefetch.nextOffset=162)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.branch .notEqual 5) 2 (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .di=0 then 165 else 170) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.regs .di=0 then [0xb0] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.regs .di=0 then 166 else 170) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨middle,event1,run1,core1,bios1,arch1,ip1,zero1,regs1,common1,data1,words1,quiet1⟩ :=
    fullCompile_print_test_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry queueBefore cursorBefore platform quiet
  have window := fullCompile_print_originalWindow compiled common1.runtimeWrites (offset:=163) (length:=3) (by decide) (by decide)
  have bytes : FullImageShortBranchBytes 5 .notEqual middle.bus.machine 163 := by
    constructor <;> rw [common1.codeSegment]
    · exact window 0 (by decide)
    · exact window 1 (by decide)
  have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by rw [common1.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event2,run2,core2,bios2,arch2,common2,data2,prefetch2,words2,ready2⟩ :=
    fullImage_short_branch_bios_execution 5 .notEqual true world profiles haltProfile waitProfile common1 data1 bytes fixed
      (by decide) ip1 quiet1.queue quiet1.cursor (by intro _;decide) platform {quiet1.toNativeReady with inputs:=rfl}
  have zero : middle.bus.machine.arch.flags.zero=decide (before.bus.machine.arch.regs .di=0) := by
    by_cases h : before.bus.machine.arch.regs .di=0
    · simpa only [h,decide_true] using zero1.mpr h
    · have flag : middle.bus.machine.arch.flags.zero=false := by
        cases f : middle.bus.machine.arch.flags.zero with
        | false => rfl
        | true => exact False.elim (h (zero1.mp f))
      simpa only [h,decide_false] using flag
  have arch : final.bus.machine.arch=SectorLisp.X86.execute (.branch .notEqual 5) 2 (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch) := by rw [arch2,arch1];rfl
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .di=0 then 165 else 170) := by
    rw [arch2]
    change (SectorLisp.X86.execute (.branch .notEqual 5) 2 middle.bus.machine.arch).ip=_
    simp only [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,ip1,zero,SectorLisp.X86.setIp]
    by_cases h : before.bus.machine.arch.regs .di=0 <;> simp only [h,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;> rfl
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments := by
    rw [arch]
    change (SectorLisp.X86.execute (.branch .notEqual 5) 2 (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch)).regs=_ ∧
      (SectorLisp.X86.execute (.branch .notEqual 5) 2 (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch)).memory=_ ∧
      (SectorLisp.X86.execute (.branch .notEqual 5) 2 (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch)).segments=_
    cases choice : SectorLisp.X86.conditionHolds (SectorLisp.X86.evlisTest auxiliary before.bus.machine.arch).flags .notEqual <;>
      simp only [SectorLisp.X86.execute,choice,Bool.false_eq_true,ite_true,ite_false,SectorLisp.X86.setIp] <;> exact ⟨rfl,rfl,rfl⟩
  have word : fullImageFreshTripleWord middle.bus.machine 164=0xb005 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [common1.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 164+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 165 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 164)=5 at low
    change middle.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 165)=0xb0 at high
    rw [low,high];rfl
  have consumed : (fullImageShortBranchConsumed true middle.bus.machine 163).prefetch={bytes:=[0xb0],nextOffset:=166} := by
    change (fullImageGcPairConsumed middle.bus.machine 164 (fullImageFreshTripleWord middle.bus.machine 164)).prefetch=_
    rw [word];rfl
  have queue : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.regs .di=0 then [0xb0] else []) := by
    rw [prefetch2]
    simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,zero,consumed]
    split <;> simp_all
  have cursor : final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.regs .di=0 then 166 else 170) := by
    rw [prefetch2]
    simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,zero,consumed]
    by_cases h : before.bus.machine.arch.regs .di=0
    · simp [h]
    · simp only [h,decide_false,Bool.not_false,ite_true,ite_false]
      rw [fullImage_short_branch_arch]
      have actual := ip
      rw [arch2,if_neg h] at actual
      exact actual
  have testBytes : FullImageNativeTestDiBytes before.bus.machine 161 := by
    have code := fullCompile_print_originalWindow compiled pre.runtimeWrites (offset:=161) (length:=2) (by decide) (by decide)
    constructor <;> rw [pre.codeSegment]
    · exact code 0 (by decide)
    · exact code 1 (by decide)
  have cpu1 := fullImage_native_cpu_step_restrict (fullImage_native_test_di_returned_cpu true profiles 161 auxiliary before testBytes entry) core1
  have cpu2 := fullImage_native_cpu_step_restrict (fullImage_short_branch_returned_cpu 5 .notEqual true profiles 163 middle bytes ip1) core2
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  exact ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),SectorLisp.X86.bios_execution_base_steps cpu world,
    arch,ip,frame.1,frame.2.1,frame.2.2,common2,data2,queue,cursor,fun offset => (words2 offset).trans (words1 offset),quiet.trans (quiet1.toNativeReady.trans ready2)⟩

theorem fullCompile_print_dispatch_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=159)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.printArgumentsBranch auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .si=0 then 165 else 170) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .si ∧
      (∀ reg,reg≠.si → reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.regs .si=0 then [0xb0] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.regs .si=0 then 166 else 170) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨middle,event1,run1,cpu1,core1,bios1,arch1,ip1,si1,di1,flags1,common1,data1,words1,quiet1⟩ :=
    fullCompile_print_xchg_bios_events world profiles haltProfile waitProfile compiled pre data entry platform quiet
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,ip2,regs2,memory2,segments2,common2,data2,queue2,cursor2,words2,ready2⟩ :=
    fullCompile_print_test_branch_bios_events world auxiliary profiles haltProfile waitProfile compiled common1 data1 ip1 quiet1.queue quiet1.cursor
      platform {quiet1.toNativeReady with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 cpu2
  have arch : final.bus.machine.arch=SectorLisp.X86.printArgumentsBranch auxiliary before.bus.machine.arch := by rw [arch2,arch1];rfl
  have registers (reg : Reg) (notSi : reg≠.si) (notDi : reg≠.di) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [regs2,arch1]
    simp [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,notSi,notDi]
  exact ⟨final,_,.next run1 run2,cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,
    arch,by simpa only [di1] using ip2,(congrFun regs2 .si).trans si1,(congrFun regs2 .di).trans di1,registers,common2,data2,
    by simpa only [di1] using queue2,by simpa only [di1] using cursor2,fun offset => (words2 offset).trans (words1 offset),
    quiet1.toNativeReady.trans ready2⟩
end SlispCompiler.Correctness
