import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageEqReturnKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyBinarySourceEntryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyEqSourceBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_apply_eq_source_keyboard_bios_events
    (effects : AssemblyLisp.PrimitiveEffects) (world : SectorLisp.X86.BiosWorld)
    (dispatchAuxiliary xorAuxiliary falseAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    AssemblyLisp.Apply effects semantic.eval (.atom symbol) arguments localEnvironment output.eval result observations ∧ sourceReserve=16 ∧
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 21 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 21 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 21 before.bus.machine.arch final.bus.machine.arch world world observations ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧ SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨model,sourceSize,noObservations,first,tail,second,rest,middle,events1,cell,secondCell,run1,cpu1,core1,bios1,ip1,di1,ax1,si1,boundFirst,boundSecond,zero1,stack1,common1,data1,words1,queue1,cursor1,ready1,memory1,keyboard1⟩ :=
    fullCompile_apply_binary_source_entry_keyboard_bios_events world dispatchAuxiliary profiles haltProfile waitProfile compiled pre keyboard data source
      (Or.inr kind) operatorWord argumentWord entry platform quiet
  obtain ⟨sameOutput,sameResult,_,_⟩ := runtime_apply_eq_source_result source kind cell secondCell
  subst output;subst result;subst observations
  have notCons := runtime_apply_eq_not_cons kind
  have entry1 : middle.bus.machine.arch.ip=281 := by simpa only [ite_eq_right notCons] using ip1
  have queued1 : middle.bus.machine.prefetch.bytes=[0x31] := by simpa only [ite_eq_right notCons] using queue1
  have next1 : middle.bus.machine.prefetch.nextOffset=282 := by simpa only [ite_eq_right notCons] using cursor1
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [stack1];exact upper
  obtain ⟨final,events2,run2,cpu2,core2,bios2,result2,returned2,stack2,common2,data2,words2,quiet2,memory2,keyboard2⟩ :=
    fullCompile_eq_return_keyboard_bios_events world xorAuxiliary falseAuxiliary profiles haltProfile waitProfile compiled common1 keyboard1 data1 entry1 upper1
      platform queued1 next1 {ready1 with inputs:=rfl}
  have represented := SectorLisp.X86.assembly_eq_machine_word pre.representation.runtime.evaluation.heap.capacity boundFirst boundSecond
  have encoded : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (AssemblyLisp.eqResult first second) := by
    rw [represented,result2,ax1,di1]
    by_cases same : SectorLisp.X86.encodePtr first=SectorLisp.X86.encodePtr second
    · simp only [same,ite_eq_left];rfl
    · have opposite : SectorLisp.X86.encodePtr second≠SectorLisp.X86.encodePtr first := fun equal => same equal.symm
      simp only [ite_eq_right same,ite_eq_right opposite];rfl
  have resultBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (AssemblyLisp.eqResult first second) := by
    unfold AssemblyLisp.eqResult
    split
    · change (4 : Nat)<32768;decide
    · change (0 : Nat)<32768;decide
  have cpu : SectorLisp.X86.RuntimeCore.Steps 21 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  refine ⟨model,.eq kind cell secondCell,sourceSize,final,_,RunControl.steps_trans run1 run2,cpu,
    fullImageGcArchitectureCore_steps_trans core1 core2,SectorLisp.X86.bios_execution_base_steps cpu world,encoded,resultBound,?_,?_,
    common2,data2,(fun offset => (words2 offset).trans (words1 offset)),{quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},stub.memory_frame (memory2.trans memory1),keyboard2⟩
  · rw [returned2,stack1];exact words1 _
  · rw [stack2,stack1]
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_eq_source_keyboard_bios_events
