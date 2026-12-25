import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeCons14KeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyBinarySourceEntryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyConsSourceBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_apply_cons_source_keyboard_bios_events
    (effects : AssemblyLisp.PrimitiveEffects) (world : SectorLisp.X86.BiosWorld)
    (dispatchAuxiliary : Bool) (profiles : ExecutionData.Profiles)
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
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (nativeReserve : 15904≤reserve) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    AssemblyLisp.Apply effects semantic.eval (.atom symbol) arguments localEnvironment output.eval result observations ∧ sourceReserve=16 ∧
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 31 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 31 before.bus.machine.arch final.bus.machine.arch world world observations ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧ SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      image.initialHeap.size≤output.eval.data.next ∧
      FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨model,sourceSize,noObservations,first,tail,second,rest,middle,events1,cell,secondCell,run1,cpu1,core1,bios1,ip1,di1,ax1,si1,boundFirst,boundSecond,zero1,stack1,common1,data1,words1,queue1,cursor1,ready1,memory1,keyboard1⟩ :=
    fullCompile_apply_binary_source_entry_keyboard_bios_events world dispatchAuxiliary profiles haltProfile waitProfile compiled pre keyboard data source
      (Or.inl kind) operatorWord argumentWord entry platform quiet
  obtain ⟨sameOutput,sameResult,_,_,capacity⟩ := runtime_apply_cons_source_result source kind cell secondCell
  subst output;subst result;subst observations
  have symbolEq := runtime_apply_cons_symbol kind
  have entry1 : middle.bus.machine.arch.ip=240 := by simpa only [ite_eq_left symbolEq] using ip1
  have freshQueue : middle.bus.machine.prefetch.bytes=[] := by simpa only [ite_eq_left symbolEq] using queue1
  have freshCursor : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip := by
    rw [entry1];simpa only [ite_eq_left symbolEq] using cursor1
  have quiet1 : FullImageGcRecursiveEventQuiet middle middle := {ready1.fresh freshQueue freshCursor with inputs:=rfl}
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [stack1];exact upper
  obtain ⟨final,events2,run2,core2,bios2,common2,returned2,result2,di2,si2,stack2,data2,words2,quiet2,frame2,stub2,keyboard2⟩ :=
    fullCompile_native_cons14_keyboard_bios_events world profiles haltProfile waitProfile compiled common1 (stub.memory_frame memory1) keyboard1 data1 entry1 nativeReserve capacity staticBound
      di1 ax1 boundFirst boundSecond upper1 platform quiet1
  have core : SectorLisp.X86.ArchitectureCore.Steps 31 before.bus.machine.arch final.bus.machine.arch := fullImageGcArchitectureCore_steps_trans core1 core2
  have resultBound : SectorLisp.X86.PtrInHeap (AssemblyConcrete.runtimeAlloc semantic first second).eval.data.next (.cell semantic.eval.data.next) := by
    change semantic.eval.data.next<semantic.eval.data.next+1;omega
  have nextStatic : image.initialHeap.size≤(AssemblyConcrete.runtimeAlloc semantic first second).eval.data.next := by
    change image.initialHeap.size≤semantic.eval.data.next+1;omega
  refine ⟨model,.cons kind cell secondCell,sourceSize,final,_,RunControl.steps_trans run1 run2,core,
    SectorLisp.X86.bios_execution_append bios1 bios2,result2,resultBound,?_,?_,nextStatic,
    common2,data2,(fun offset bounded => (words2 offset bounded).trans (words1 offset)),{quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},stub2,keyboard2⟩
  · rw [returned2,stack1];exact words1 _
  · rw [stack2,stack1]
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_cons_source_keyboard_bios_events
