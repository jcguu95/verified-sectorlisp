import SlispCompiler.Correctness.FullImagePrintAtomKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintCellHeadRouteKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintTailDispatchExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintCloseKeyboardEvents

/- Proper-list constructor of mutual machine induction, under its uniform head IH.
This theorem does not postulate a selected successful head history.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_proper_keyboard_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {address headReserve limit : Nat} {head : Ptr} {marker : Byte}
    {registers middle : AssemblyPrinter.PrintRegisters} {headRequests : List SectorLisp.X86.TeletypeRequest}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (fetched : AssemblyLisp.fetch semantic.eval (.cell address)=some (head,.atom 0))
    (headIH : FullImagePrintObjectKeyboardRefinement image semantic head (AssemblyPrinter.putCharacter registers marker)
      middle headRequests headReserve limit environment profiles haltProfile waitProfile) :
    FullImagePrintListKeyboardRefinement image semantic address marker registers (AssemblyPrinter.putCharacter middle 41)
      (AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests++AssemblyPrinter.characterRequests ⟨0,2⟩ 41)
      (headReserve+4) limit environment profiles haltProfile waitProfile := by
  intro world before spare keyboardCursor pre data stub keyboard entry si al dx platform quiet
  obtain ⟨called,events0,run0,bios0,ip0,si0,sp0,pair0,regs0,saved0,tail0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_cell_head_route_keyboard_events (childReserve:=15902+headReserve+spare)
      world auxiliary testAuxiliary profiles haltProfile waitProfile compiled pre keyboard stub data entry (by omega) (by omega)
      (by have := pre.room.lower;omega) fetched si platform quiet
  rw [al] at bios0 pair0
  rw [fullImage_print_context_execution pre] at bios0
  have headReserveEq : 15902+headReserve+spare+2=15904+headReserve+spare := by omega
  rw [headReserveEq] at pre0
  have sourcePair : SectorLisp.X86.printRegistersOf called.bus.machine.arch=AssemblyPrinter.putCharacter registers marker := by
    change (⟨called.bus.machine.arch.regs .ax,called.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=_
    rw [pair0];exact AssemblyPrinter.put_character_same_dx marker dx
  let afterMarker : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++AssemblyPrinter.characterRequests ⟨0,2⟩ marker}
  obtain ⟨headCount,printed,eventsH,runH,biosH,ipH,spH,pairH,regsH,preH,dataH,stubH,wordsH,quietH,keyboardH⟩ :=
    headIH afterMarker called spare keyboardCursor pre0 data0 stub0 ⟨keyboard0.queue,keyboard0.code,keyboard0.vector,keyboard0.stub⟩ ip0 si0 sourcePair platform {quiet0 with inputs:=rfl}
  have originalLower : 4≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have dec0 : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have dec1 : ((before.bus.machine.arch.regs .sp-2)-2).toNat=(before.bus.machine.arch.regs .sp-2).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by rw [dec0];omega)
  have calledSp : (called.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [sp0,dec1,dec0];omega
  have printedStack : printed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by
    rw [spH,sp0];exact BitVec.sub_add_cancel _ _
  have printedSp : (printed.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [printedStack];exact dec0
  have upperH : (printed.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [printedSp];have := pre.room.upper;omega
  have entryH : printed.bus.machine.arch.ip=131 := ipH.trans saved0
  have tailH : SectorLisp.X86.loadWord printed.bus.machine.arch .ss (printed.bus.machine.arch.regs .sp)=0 := by
    rw [spH]
    have offset : (called.bus.machine.arch.regs .sp+2).toNat=(called.bus.machine.arch.regs .sp).toNat+2 := by
      rw [BitVec.toNat_add]
      change ((called.bus.machine.arch.regs .sp).toNat+2)%65536=(called.bus.machine.arch.regs .sp).toNat+2
      apply Nat.mod_eq_of_lt;rw [calledSp];have := pre.room.upper;omega
    exact (wordsH _ (by rw [offset];omega) (by rw [offset,calledSp];have := pre.room.upper;omega)).trans tail0
  have currentH : FullImageExecutionPre image semantic printed.bus.machine.arch limit (15904+headReserve+spare+2) :=
    preH.toExecutionPre (by omega)
  let afterHead : SectorLisp.X86.BiosWorld :=
    {afterMarker with teletype:=afterMarker.teletype++headRequests}
  obtain ⟨tailCount,tailState,eventsT,runT,coreT,biosT,ipT,siT,spT,axT,regsT,memoryT,segmentsT,preT,dataT,wordsT,quietT⟩ :=
    fullCompile_print_tail_dispatch_execution_bios_events afterHead testAuxiliary profiles haltProfile waitProfile
      compiled currentH dataH entryH upperH platform {quietH with inputs:=rfl}
  have tailEntry : tailState.bus.machine.arch.ip=145 := by rw [ipT,tailH];rfl
  have tailStack : tailState.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [spT,printedStack];exact BitVec.sub_add_cancel _ _
  have parentReserveEq : 15904+headReserve+spare+2+2=15904+(headReserve+4)+spare := by omega
  rw [parentReserveEq] at preT
  obtain ⟨final,eventsC,runC,coreC,biosC,ipC,spC,pairC,regsC,segmentsC,preC,dataC,stubC,wordsC,quietC,keyboardC⟩ :=
    fullCompile_print_close_keyboard_events afterHead auxiliary profiles haltProfile waitProfile compiled preT dataT
      (stubH.memory_frame memoryT) (keyboardH.memory_frame memoryT) tailEntry (by omega) platform {quietT with inputs:=rfl}
  have closeRequests : AssemblyPrinter.characterRequests ⟨0,2⟩ (41 : SectorLisp.X86.Byte)=[(⟨41,0,2⟩ : SectorLisp.X86.TeletypeRequest)] := rfl
  have observed := SectorLisp.X86.bios_execution_append bios0
    (SectorLisp.X86.bios_execution_append biosH (SectorLisp.X86.bios_execution_append biosT biosC))
  have originalWord (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord tailState.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (wordsT offset).trans ((wordsH offset (by rw [calledSp];omega) bounded).trans (words0 offset above bounded))
  refine ⟨((if marker=BitVec.ofNat 8 13 then 17 else 11)+(5+(if decide (32768≤(SectorLisp.X86.encodePtr head).toNat) then 2 else 3)))+(headCount+(tailCount+9)),final,_,RunControl.steps_trans run0 (RunControl.steps_trans runH (RunControl.steps_trans runT runC)),?_,?_,?_,?_,
    fun reg ax dx si sp => (regsC reg ax dx sp).trans ((regsT reg ax si sp).trans ((regsH reg ax dx si sp).trans (regs0 reg ax dx si sp))),
    preC,dataC,stubC,?_,{quietC with inputs:=quietC.inputs.trans (quietT.inputs.trans (quietH.inputs.trans quiet0.inputs))},
    ⟨keyboardC.queue,keyboardC.code,keyboardC.vector,keyboardC.stub⟩⟩
  · rw [closeRequests]
    simpa only [afterMarker,afterHead,List.append_assoc,List.nil_append,List.map_append,List.map_cons,List.map_nil] using observed
  · rw [ipC,tailStack];exact originalWord _ (Nat.le_refl _) pre.room.upper
  · rw [spC,tailStack]
  · rw [pairC]
    apply AssemblyPrinter.put_character_same_dx
    exact (regsT .dx (by decide) (by decide) (by decide)).trans (congrArg AssemblyPrinter.PrintRegisters.dx pairH)
  · intro offset above bounded
    exact (wordsC offset (by rw [tailStack];exact above) bounded).trans (originalWord offset above bounded)
theorem fullCompile_print_proper_atom_keyboard_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {address offset headReserve limit : Nat} {marker : Byte}
    {registers middle : AssemblyPrinter.PrintRegisters} {headRequests : List SectorLisp.X86.TeletypeRequest}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (fetched : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom offset,.atom 0))
    (printed : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom offset) (AssemblyPrinter.putCharacter registers marker) middle headRequests headReserve) :
    FullImagePrintListKeyboardRefinement image semantic address marker registers (AssemblyPrinter.putCharacter middle 41)
      (AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests++AssemblyPrinter.characterRequests ⟨0,2⟩ 41)
      (headReserve+4) limit environment profiles haltProfile waitProfile :=
  fullCompile_print_proper_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched
    (fullCompile_print_atom_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled printed)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_proper_keyboard_refinement

#print axioms SlispCompiler.Correctness.fullCompile_print_proper_atom_keyboard_refinement
