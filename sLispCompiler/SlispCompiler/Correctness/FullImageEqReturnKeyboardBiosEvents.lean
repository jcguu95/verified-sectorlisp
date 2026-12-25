import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageEqReturnBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_eq_return_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary falseAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=281)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform)
    (queue : before.bus.machine.prefetch.bytes=[0x31]) (next : before.bus.machine.prefetch.nextOffset=282)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.regs .ax=(if before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di then 4 else 0) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,ip1,ax1,zero1,regs1,memory1,segments1,common1,data1,words1,queue1,next1,ready1⟩ :=
    fullCompile_eq_compare_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry platform queue next ready
  have stack1 : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := regs1 .sp (by decide)
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [stack1];exact upper
  by_cases same : before.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .di
  · have entry1 : middle.bus.machine.arch.ip=285 := by simpa only [ite_eq_left same] using ip1
    have queued1 : middle.bus.machine.prefetch.bytes=[0xb0] := by simpa only [ite_eq_left same] using queue1
    have cursor1 : middle.bus.machine.prefetch.nextOffset=286 := by simpa only [ite_eq_left same] using next1
    have axZero : middle.bus.machine.arch.regs .ax=0 := by rw [ax1,same];exact BitVec.xor_self
    obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,returned2,stack2,memory2,segments2,common2,data2,words2,quiet2⟩ :=
      fullCompile_eq_truth_return_bios_events world profiles haltProfile waitProfile compiled common1 data1 entry1 axZero upper1
        platform queued1 cursor1 {ready1 with inputs:=rfl}
    have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
    refine ⟨final,_,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,
      SectorLisp.X86.bios_execution_base_steps cpu world,?_,?_,?_,common2,data2,
      (fun offset => (words2 offset).trans (words1 offset)),{quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},memory2.trans memory1,keyboard.memory_frame (memory2.trans memory1)⟩
    · simpa only [ite_eq_left same] using result2
    · rw [returned2,stack1];exact words1 _
    · rw [stack2,stack1]
  · have entry1 : middle.bus.machine.arch.ip=371 := by simpa only [ite_eq_right same] using ip1
    have queued1 : middle.bus.machine.prefetch.bytes=[] := by simpa only [ite_eq_right same] using queue1
    have cursor1 : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip := by
      rw [entry1];simpa only [ite_eq_right same] using next1
    have quiet1 : FullImageGcRecursiveEventQuiet middle middle := {ready1.fresh queued1 cursor1 with inputs:=rfl}
    obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,returned2,stack2,memory2,segments2,common2,data2,words2,quiet2⟩ :=
      fullCompile_eq_false_return_bios_events world falseAuxiliary profiles haltProfile waitProfile compiled common1 data1 entry1 upper1 platform quiet1
    have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
    refine ⟨final,_,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,
      SectorLisp.X86.bios_execution_base_steps cpu world,?_,?_,?_,common2,data2,
      (fun offset => (words2 offset).trans (words1 offset)),{quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},memory2.trans memory1,keyboard.memory_frame (memory2.trans memory1)⟩
    · simpa only [ite_eq_right same] using result2
    · rw [returned2,stack1];exact words1 _
    · rw [stack2,stack1]
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eq_return_keyboard_bios_events
