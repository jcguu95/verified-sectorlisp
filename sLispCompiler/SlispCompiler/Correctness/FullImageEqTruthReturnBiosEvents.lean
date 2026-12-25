import SlispCompiler.Correctness.FullImageAtomTestBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeRetLiveExecution

/- Real MOV AL,4 and near RET use the actual caller word.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEqTruthReturnArch (st : SectorLisp.X86.State) : SectorLisp.X86.State :=
  SectorLisp.X86.execute .ret 1 (fullImageMoveAlArch 4 st)

theorem fullCompile_eq_truth_return_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=285)
    (operatorWord : before.bus.machine.arch.regs .ax=0)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform)
    (queue : before.bus.machine.prefetch.bytes=[0xb0]) (next : before.bus.machine.prefetch.nextOffset=286)
    (quiet : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageEqTruthReturnArch before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=4 ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨_,_,bytes,retByte,_,_,_⟩ := fullCompile_atom_tail_bytes compiled pre.runtimeWrites pre.codeSegment
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨middle,event1,run1,core1,arch1,common1,data1,prefetch1,words1,ready1⟩ :=
    fullImage_move_al_execution true profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      queue next (by intro _;decide) platform quiet
  have ip1 : middle.bus.machine.arch.ip=287 := by
    rw [arch1];change before.bus.machine.arch.ip+2=287;rw [entry];rfl
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch1];exact ⟨rfl,rfl,rfl⟩
  have window := fullCompile_atomTail_originalWindow compiled pre.runtimeWrites (offset:=285) (length:=3) (by decide)
  have word : fullImageFreshTripleWord before.bus.machine 286=0xc304 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 286+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 287 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 286)=4 at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 287)=0xc3 at high
    rw [low,high];rfl
  have queue1 : middle.bus.machine.prefetch.bytes=[0xc3] := by
    rw [prefetch1]
    change (fullImageGcPairConsumed before.bus.machine 286 (fullImageFreshTripleWord before.bus.machine 286)).prefetch.bytes=[0xc3]
    rw [word];rfl
  have next1 : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+1 := by rw [prefetch1,ip1];rfl
  have opcode1 : middle.bus.machine.arch.memory (SectorLisp.X86.physical
      (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0xc3 := by rw [frame1.1,frame1.2.1,ip1];exact retByte
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [frame1.2.2];exact upper
  obtain ⟨final,event2,run2,core2,cpu2,bios2,arch2,returned,stack,registers,common2,words2,quiet2⟩ :=
    fullImage_native_ret_live_execution world true profiles haltProfile waitProfile common1 opcode1 queue1 next1 upper1
      platform {ready1 with inputs:=rfl}
  have cpu1 := fullImage_native_cpu_step_restrict (fullImage_move_al_returned_cpu 4 true profiles 285 before bytes entry) core1
  have arch : final.bus.machine.arch=fullImageEqTruthReturnArch before.bus.machine.arch := by rw [arch2,arch1];rfl
  have result : final.bus.machine.arch.regs .ax=4 := by
    rw [registers .ax (by decide),arch1]
    simp [fullImageMoveAlInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.RuntimeCore.readByteSource,
      SectorLisp.X86.byteMoveData,SectorLisp.X86.writeByteLocation,SectorLisp.X86.writeByteReg,
      SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,SectorLisp.X86.setReg,SectorLisp.X86.setIp,operatorWord]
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

end SlispCompiler.Correctness
