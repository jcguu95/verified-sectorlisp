import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageApplyCarBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_apply_car_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment arguments first rest value other : Ptr}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 34))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next value ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,ip1,firstWord,firstBound,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_builtin_selection_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data cell
      functionWord (by decide) (by decide) argumentWord entry platform quiet
  have entry1 : middle.bus.machine.arch.ip=385 := by simpa [fullImageBuiltinSelectionTarget] using ip1
  have sourceWords := SectorLisp.X86.assembly_fetch_words common1.representation.runtime.evaluation firstCell
  have valueWord : SectorLisp.X86.loadWord middle.bus.machine.arch .ds (middle.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr value := by
    rw [firstWord];exact sourceWords.2.1
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [frame1.registers .sp (by decide)];exact upper
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,result2,returned2,stack2,memory2,segments2,common2,data2,words2,quiet2⟩ :=
    fullCompile_car_return_bios_events world false profiles haltProfile waitProfile compiled common1 data1 entry1 valueWord quiet1.queue
      (by rw [quiet1.cursor,entry1];rfl) upper1 platform {quiet1.toNativeReady with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  refine ⟨final,_,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,
    SectorLisp.X86.bios_execution_base_steps cpu world,result2,sourceWords.1.1,?_,?_,common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_,memory2.trans frame1.memory,keyboard.memory_frame (memory2.trans frame1.memory)⟩
  · rw [returned2,frame1.registers .sp (by decide)];exact words1 _
  · rw [stack2,frame1.registers .sp (by decide)]
  · exact {quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_car_keyboard_bios_events
