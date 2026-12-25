import SlispCompiler.Correctness.FullImagePrintReturnedSourceResources
import SlispCompiler.Correctness.FullImageApplyPrintSourceEntryRegistersBiosEvents
import SlispCompiler.Correctness.PrintSourceBudgetExtraction
import SlispCompiler.Correctness.FullImagePrintObjectKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintDxRepresentation
/- Complete original Apply334 PRINT with SAME returned keyboard environment.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_apply_print_source_nonempty_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (dispatchAuxiliary markerAuxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {worldAfter : SectorLisp.X86.BiosWorld}
    {before : InputControl.State Memory} {symbol limit sourceReserve spareReserve : Nat}
    {localEnvironment arguments result : Ptr} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.print) (argumentsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next arguments)
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments) (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (nonNil : arguments≠.atom 0)
    (observed : SectorLisp.X86.observeBiosEvents world observations=some worldAfter) :
    AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.atom symbol) arguments localEnvironment output result observations ∧
    sourceReserve=max 16 (policy.printReserve semantic arguments) ∧
    ∃ count final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world worldAfter observations ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments ∧
      FullImageReturnedExecutionPre image output final.bus.machine.arch limit (15904+sourceReserve+spareReserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ wordOffset : Word,(before.bus.machine.arch.regs .sp).toNat≤wordOffset.toNat → wordOffset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImagePrintDxRep output.eval.data.next (final.bus.machine.arch.regs .dx) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor := by
  obtain ⟨meaning,size,first,rest,middle,events0,fetched,fits,run0,cpu0,core0,bios0,ip0,si0,di0,
    firstBound,sp0,pre0,data0,queue0,cursor0,words0,ax0,memory0,ready0⟩ :=
    fullCompile_apply_print_source_entry_registers_bios_events world dispatchAuxiliary markerAuxiliary
      profiles haltProfile waitProfile compiled pre data source kind argumentsBound operatorWord argumentWord entry platform quiet
  have at170 : middle.bus.machine.arch.ip=170 := by simpa only [ite_eq_right nonNil] using ip0
  have fresh : middle.bus.machine.prefetch.bytes=[] := by simpa only [ite_eq_right nonNil] using queue0
  have cursor : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip := by
    rw [at170];simpa only [ite_eq_right nonNil] using cursor0
  have quiet0 := ready0.fresh fresh cursor
  obtain ⟨registers,requests,objectReserve,budget,covered,outputEq,observationsEq,returned,resultBound⟩ :=
    AssemblyConcrete.print_stack_fits_nonempty_budget fits nonNil
  have pair0 : SectorLisp.X86.printRegistersOf middle.bus.machine.arch=
      (⟨BitVec.ofNat 16 28,SectorLisp.X86.encodePtr localEnvironment⟩ : AssemblyPrinter.PrintRegisters) := by
    simp only [SectorLisp.X86.printRegistersOf,ax0,pre0.environmentWord]
  have actualBudget : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      first (SectorLisp.X86.printRegistersOf middle.bus.machine.arch) registers requests objectReserve := by
    rw [pair0];exact budget
  have objectCovered : objectReserve≤sourceReserve := by rw [size];omega
  let objectSpare := sourceReserve-objectReserve+spareReserve
  have reserveEq : 15904+objectReserve+objectSpare=15904+sourceReserve+spareReserve := by dsimp [objectSpare];omega
  have objectPre : FullImageExecutionPre image semantic middle.bus.machine.arch limit (15904+objectReserve+objectSpare) := by
    rw [reserveEq];exact pre0.toExecutionPre
  obtain ⟨count,final,events1,run1,bios1,ip1,sp1,pair1,regs1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    fullCompile_print_object_keyboard_events (spare:=objectSpare) world markerAuxiliary testAuxiliary profiles haltProfile waitProfile
      compiled objectPre data0 (stub.memory_frame memory0) (keyboard.memory_frame memory0) actualBudget at170 si0 platform {quiet0 with inputs:=rfl}
  have initialDx : FullImagePrintDxRep semantic.eval.data.next (SectorLisp.X86.printRegistersOf middle.bus.machine.arch).dx := by
    rw [pair0];exact ⟨localEnvironment,rfl,pre.environmentBound⟩
  have printedDx := fullImage_print_object_budget_dx_rep actualBudget initialDx
  have finalDx : FullImagePrintDxRep output.eval.data.next (final.bus.machine.arch.regs .dx) := by
    rw [outputEq]
    change FullImagePrintDxRep semantic.eval.data.next (SectorLisp.X86.printRegistersOf final.bus.machine.arch).dx
    rw [pair1];exact printedDx
  have bios := SectorLisp.X86.bios_execution_append bios0 bios1
  have eventBios : SectorLisp.X86.BiosExecution (11+count) before.bus.machine.arch final.bus.machine.arch
      world {world with teletype:=world.teletype++(requests)} observations := by
    rw [observationsEq]
    simpa only [List.nil_append] using bios
  have worldEq := Option.some.inj ((SectorLisp.X86.bios_execution_observed eventBios).symm.trans observed)
  have exactBios : SectorLisp.X86.BiosExecution (11+count) before.bus.machine.arch final.bus.machine.arch
      world worldAfter observations := by
    simpa only [worldEq] using eventBios
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor := by
    rw [←worldEq]
    exact ⟨keyboard1.queue,keyboard1.code,keyboard1.vector,keyboard1.stub⟩
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result :=
    (congrArg AssemblyPrinter.PrintRegisters.ax pair1).trans returned
  have outputPre : FullImageReturnedExecutionPre image output final.bus.machine.arch limit
      (15904+sourceReserve+spareReserve+2) := by
    rw [outputEq,←reserveEq];exact pre1.printed_source _
  refine ⟨meaning,size,11+count,final,_,RunControl.steps_trans run0 run1,
    SectorLisp.X86.bios_execution_steps exactBios,exactBios,ax,resultBound,?_,?_,
    (regs1 .di (by decide) (by decide) (by decide) (by decide)).trans di0,
    outputPre,data1,stub1,?_,{quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},finalDx,finalKeyboard⟩
  · rw [ip1,sp0];exact words0 _
  · rw [sp1,sp0]
  · intro wordOffset above bounded
    exact (words1 wordOffset (by rw [sp0];exact above) bounded).trans (words0 wordOffset)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_print_source_nonempty_keyboard_events
