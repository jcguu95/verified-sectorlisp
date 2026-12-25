import SlispCompiler.Correctness.FullImagePrintReturnedSourceResources
import SlispCompiler.Correctness.FullImageApplyPrintSourceEntryRegistersBiosEvents
import SlispCompiler.Correctness.PrintSourceBudgetExtraction
import SlispCompiler.Correctness.FullImagePrintObjectKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintDxRepresentation
import SlispCompiler.Correctness.FullImagePrintCharacterCallKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintNilMarkerExecutionBiosEvents
/- Complete original Apply334 PRINT with SAME returned keyboard environment.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_apply_print_source_empty_keyboard_events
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
    (empty : arguments=.atom 0)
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
  have at165 : middle.bus.machine.arch.ip=165 := by simpa only [empty,ite_true] using ip0
  have queue : middle.bus.machine.prefetch.bytes=[0xb0] := by simpa only [empty,ite_true] using queue0
  have cursor : middle.bus.machine.prefetch.nextOffset=166 := by simpa only [empty,ite_true] using cursor0
  obtain ⟨marked,eventM,runM,cpuM,coreM,biosM,ipM,alM,axM,regsM,segmentsM,memoryM,flagsM,preM,dataM,wordsM,quietM⟩ :=
    fullCompile_print_nil_marker_execution_bios_events world profiles haltProfile waitProfile compiled pre0.toExecutionPre data0 at165
      queue cursor platform {ready0 with inputs:=rfl}
  have callReserveEq : (15902+sourceReserve+spareReserve)+2=15904+sourceReserve+spareReserve := by omega
  have callPre : FullImageExecutionPre image semantic marked.bus.machine.arch limit ((15902+sourceReserve+spareReserve)+2) := by
    rw [callReserveEq];exact preM
  obtain ⟨returnedState,eventsC,runC,coreC,biosC,ipC,spC,pairC,regsC,segmentsC,preC,dataC,stubC,wordsC,quietC,keyboardC⟩ :=
    fullCompile_print_character_queued_call_keyboard_events world markerAuxiliary profiles haltProfile waitProfile
      compiled callPre dataM (stub.memory_frame (memoryM.trans memory0)) (keyboard.memory_frame (memoryM.trans memory0)) ipM (by omega) quietM.queue quietM.cursor platform {quietM.toNativeReady with inputs:=rfl}
  have contextM : fullImagePrintContext marked.bus.machine.arch=(⟨0,2⟩ : AssemblyPrinter.PrintContext) := by
    change (⟨BitVec.ofNat 8 ((marked.bus.machine.arch.regs .bx).toNat/256),
      BitVec.ofNat 8 ((marked.bus.machine.arch.regs .bx).toNat/1)⟩ : AssemblyPrinter.PrintContext)=⟨0,2⟩
    rw [preM.bx];rfl
  have alExplicit : SectorLisp.X86.readByteReg marked.bus.machine.arch .al=BitVec.ofNat 8 13 := alM.trans rfl
  rw [alExplicit,contextM] at biosC
  simp only [ite_true] at biosC
  rw [alExplicit] at pairC
  have dxM : marked.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr localEnvironment :=
    (regsM .dx (by decide)).trans pre0.environmentWord
  have sourcePairC : SectorLisp.X86.printRegistersOf returnedState.bus.machine.arch=
      AssemblyPrinter.putCharacter (⟨BitVec.ofNat 16 28,SectorLisp.X86.encodePtr localEnvironment⟩ : AssemblyPrinter.PrintRegisters) (BitVec.ofNat 8 13) := by
    exact pairC.trans (AssemblyPrinter.put_character_same_dx (BitVec.ofNat 8 13) dxM)
  let crRequests := AssemblyPrinter.characterRequests (⟨0,2⟩ : AssemblyPrinter.PrintContext) (BitVec.ofNat 8 13)
  let afterCr : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++crRequests}
  obtain ⟨registers,requests,objectReserve,budget,covered,outputEq,observationsEq,returned,resultBound⟩ :=
    AssemblyConcrete.print_stack_fits_empty_budget fits empty
  have actualBudget : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      first (SectorLisp.X86.printRegistersOf returnedState.bus.machine.arch) registers requests objectReserve := by
    rw [sourcePairC];exact budget
  have objectCovered : objectReserve≤sourceReserve := by rw [size];omega
  let objectSpare := sourceReserve-objectReserve+spareReserve
  have reserveEq : 15904+objectReserve+objectSpare=15904+sourceReserve+spareReserve := by dsimp [objectSpare];omega
  have objectPre : FullImageExecutionPre image semantic returnedState.bus.machine.arch limit (15904+objectReserve+objectSpare) := by
    rw [reserveEq,←callReserveEq];exact preC
  obtain ⟨count,final,events1,run1,bios1,ip1,sp1,pair1,regs1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    fullCompile_print_object_keyboard_events (spare:=objectSpare) afterCr markerAuxiliary testAuxiliary profiles haltProfile waitProfile
      compiled objectPre dataC stubC ⟨keyboardC.queue,keyboardC.code,keyboardC.vector,keyboardC.stub⟩ actualBudget ipC
      ((regsC .si (by decide) (by decide) (by decide)).trans ((regsM .si (by decide)).trans si0))
      platform {quietC with inputs:=rfl}
  have initialDx : FullImagePrintDxRep semantic.eval.data.next (SectorLisp.X86.printRegistersOf returnedState.bus.machine.arch).dx := by
    rw [sourcePairC];exact fullImage_print_character_dx_rep _ _ _
  have printedDx := fullImage_print_object_budget_dx_rep actualBudget initialDx
  have finalDx : FullImagePrintDxRep output.eval.data.next (final.bus.machine.arch.regs .dx) := by
    rw [outputEq]
    change FullImagePrintDxRep semantic.eval.data.next (SectorLisp.X86.printRegistersOf final.bus.machine.arch).dx
    rw [pair1];exact printedDx
  have bios := SectorLisp.X86.bios_execution_append bios0
    (SectorLisp.X86.bios_execution_append biosM (SectorLisp.X86.bios_execution_append biosC bios1))
  have eventBios : SectorLisp.X86.BiosExecution (11+(1+(14+count))) before.bus.machine.arch final.bus.machine.arch
      world {world with teletype:=world.teletype++(crRequests++requests)} observations := by
    rw [observationsEq]
    simpa only [List.nil_append,List.map_append,List.append_assoc,afterCr,crRequests] using bios
  have worldEq := Option.some.inj ((SectorLisp.X86.bios_execution_observed eventBios).symm.trans observed)
  have exactBios : SectorLisp.X86.BiosExecution (11+(1+(14+count))) before.bus.machine.arch final.bus.machine.arch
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
  refine ⟨meaning,size,11+(1+(14+count)),final,_,RunControl.steps_trans run0 (RunControl.steps_trans (.next runM (.refl _)) (RunControl.steps_trans runC run1)),
    SectorLisp.X86.bios_execution_steps exactBios,exactBios,ax,resultBound,?_,?_,
    (regs1 .di (by decide) (by decide) (by decide) (by decide)).trans
      ((regsC .di (by decide) (by decide) (by decide)).trans ((regsM .di (by decide)).trans di0)),
    outputPre,data1,stub1,?_,{quiet1 with inputs:=quiet1.inputs.trans (quietC.inputs.trans (quietM.inputs.trans ready0.inputs))},finalDx,finalKeyboard⟩
  · rw [ip1,spC,regsM .sp (by decide),sp0]
    exact (wordsC _ (by rw [regsM .sp (by decide),sp0];exact Nat.le_refl _) pre.room.upper).trans
      ((wordsM _).trans (words0 _))
  · rw [sp1,spC,regsM .sp (by decide),sp0]
  · intro wordOffset above bounded
    exact (words1 wordOffset (by rw [spC,regsM .sp (by decide),sp0];exact above) bounded).trans
      ((wordsC wordOffset (by rw [regsM .sp (by decide),sp0];exact above) bounded).trans
        ((wordsM wordOffset).trans (words0 wordOffset)))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_print_source_empty_keyboard_events
