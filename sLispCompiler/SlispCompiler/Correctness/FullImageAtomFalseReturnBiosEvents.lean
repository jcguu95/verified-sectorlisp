import SlispCompiler.Correctness.FullImageXorAxBiosEvents
import SlispCompiler.Correctness.FullImageAtomTestBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeRetLiveExecution

/- Real XOR AX,AX and near RET use the actual caller word.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAtomFalseReturnArch (auxiliary : Bool) (st : SectorLisp.X86.State) : SectorLisp.X86.State :=
  SectorLisp.X86.execute .ret 1 (fullImageXorAxArch auxiliary st)

theorem fullCompile_atom_false_return_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=371)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (queue : before.bus.machine.prefetch.bytes=[0x31]) (next : before.bus.machine.prefetch.nextOffset=372)
    (quiet : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageAtomFalseReturnArch auxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=0 ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨_,_,_,_,byte0,byte1,retByte⟩ := fullCompile_atom_tail_bytes compiled pre.runtimeWrites pre.codeSegment
  have bytes : FullImageXorAxBytes before.bus.machine 371 := ⟨byte0,byte1⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨middle,event1,run1,core1,arch1,common1,data1,prefetch1,words1,ready1⟩ :=
    fullImage_xor_ax_execution (auxiliary:=auxiliary) true profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      queue next (by intro _;decide) platform quiet
  have ip1 : middle.bus.machine.arch.ip=373 := by
    rw [arch1];change before.bus.machine.arch.ip+2=373;rw [entry];rfl
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch1];exact ⟨rfl,rfl,rfl⟩
  have window := fullCompile_atomTail_originalWindow compiled pre.runtimeWrites (offset:=371) (length:=3) (by decide)
  have word : fullImageFreshTripleWord before.bus.machine 372=0xc3c0 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 372+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 373 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 372)=0xc0 at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 373)=0xc3 at high
    rw [low,high];rfl
  have queue1 : middle.bus.machine.prefetch.bytes=[0xc3] := by
    rw [prefetch1]
    change (fullImageGcPairConsumed before.bus.machine 372 (fullImageFreshTripleWord before.bus.machine 372)).prefetch.bytes=[0xc3]
    rw [word];rfl
  have next1 : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+1 := by rw [prefetch1,ip1];rfl
  have opcode1 : middle.bus.machine.arch.memory (SectorLisp.X86.physical
      (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0xc3 := by rw [frame1.1,frame1.2.1,ip1];exact retByte
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [frame1.2.2];exact upper
  obtain ⟨final,event2,run2,core2,cpu2,bios2,arch2,returned,stack,registers,common2,words2,quiet2⟩ :=
    fullImage_native_ret_live_execution world true profiles haltProfile waitProfile common1 opcode1 queue1 next1 upper1
      platform {ready1 with inputs:=rfl}
  have cpu1 := fullImage_native_cpu_step_restrict (fullImage_xor_ax_returned_cpu true profiles 371 auxiliary before bytes entry) core1
  have arch : final.bus.machine.arch=fullImageAtomFalseReturnArch auxiliary before.bus.machine.arch := by rw [arch2,arch1];rfl
  have result : final.bus.machine.arch.regs .ax=0 := by
    rw [registers .ax (by decide),arch1]
    simp [fullImageXorAxInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
      SectorLisp.X86.wordXorData,SectorLisp.X86.setReg,SectorLisp.X86.setFlags,SectorLisp.X86.setIp]
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch2];exact frame1.1
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch2];exact frame1.2.1
  have data2 : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  refine ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,result,?_,?_,memory,segments,common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_⟩
  · rw [returned,frame1.2.2];exact words1 _
  · rw [stack,frame1.2.2]
  · exact {quiet2 with inputs:=quiet2.inputs.trans ready1.inputs}

/-- A bounded source cell drives the actual TEST/JNS false path. The branch
and true caller are derived, rather than supplied as an execution history. -/
theorem fullCompile_atom_false_tail_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary xorAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {address limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=367)
    (pointerWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr (.cell address))
    (bounded : address<semantic.eval.data.next) (_operatorWord : before.bus.machine.arch.regs .ax=50)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.atomTail4 auxiliary xorAuxiliary before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (AssemblyLisp.atomResult (.cell address)) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have sign : decide (32768 ≤ (before.bus.machine.arch.regs .di).toNat)=true :=
    (SectorLisp.X86.atom_tail_sign auxiliary before.bus.machine.arch).symm.trans
      (SectorLisp.X86.atom_tail_pointer_sign (pointer:=.cell address) pre.representation.runtime.evaluation.heap.capacity
        bounded pointerWord auxiliary)
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,arch1,ip1,regs1,memory1,segments1,common1,data1,queue1,cursor1,words1,ready1⟩ :=
    fullCompile_atom_test_branch_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry platform quiet
  have entry1 : middle.bus.machine.arch.ip=371 := by simpa only [sign,ite_true] using ip1
  have queued1 : middle.bus.machine.prefetch.bytes=[0x31] := by simpa only [sign,ite_true] using queue1
  have next1 : middle.bus.machine.prefetch.nextOffset=372 := by simpa only [sign,ite_true] using cursor1
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [regs1];exact upper
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,returned2,stack2,memory2,segments2,common2,data2,words2,quiet2⟩ :=
    fullCompile_atom_false_return_bios_events world xorAuxiliary profiles haltProfile waitProfile compiled common1 data1 entry1 upper1 platform queued1 next1 {ready1 with inputs:=rfl}
  have testSign : (SectorLisp.X86.atomTail1 auxiliary before.bus.machine.arch).flags.sign=true :=
    (SectorLisp.X86.atom_tail_sign auxiliary before.bus.machine.arch).trans sign
  have arch : final.bus.machine.arch=SectorLisp.X86.atomTail4 auxiliary xorAuxiliary before.bus.machine.arch := by
    rw [arch2,arch1]
    simp only [SectorLisp.X86.atomTail4,SectorLisp.X86.atomTail3,testSign,ite_true,
      fullImageAtomFalseReturnArch,SectorLisp.X86.builtinSiteInstruction]
    rw [fullImage_xor_ax_arch]
    rfl
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  refine ⟨final,_,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,result2,?_,?_,common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_⟩
  · rw [returned2,regs1];exact words1 _
  · rw [stack2,regs1]
  · exact {quiet2 with inputs:=quiet2.inputs.trans ready1.inputs}

end SlispCompiler.Correctness
