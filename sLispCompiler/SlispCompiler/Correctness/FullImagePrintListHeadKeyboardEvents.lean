import SlispCompiler.Correctness.FullImagePrintKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintCellHeadRouteKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintTailDispatchExecutionBiosEvents

/- Arbitrary-tail head return and real tail dispatch, under the uniform head IH.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_list_head_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {address headReserve sourceReserve spare limit : Nat} {head tail : Ptr} {marker : Byte}
    {registers middle : AssemblyPrinter.PrintRegisters} {headRequests : List SectorLisp.X86.TeletypeRequest}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (fetched : AssemblyLisp.fetch semantic.eval (.cell address)=some (head,tail))
    (covered : headReserve+4≤sourceReserve)
    (headIH : FullImagePrintObjectKeyboardRefinement image semantic head (AssemblyPrinter.putCharacter registers marker)
      middle headRequests headReserve limit environment profiles haltProfile waitProfile)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spare))
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=124) (si : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.cell address))
    (al : SectorLisp.X86.readByteReg before.bus.machine.arch .al=marker) (dx : before.bus.machine.arch.regs .dx=registers.dx)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ count final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++(AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests)}
        ((AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (fullImagePrintTailTarget (SectorLisp.X86.encodePtr tail)) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=32 ∧ final.bus.machine.arch.regs .dx=middle.dx ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp →
        final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (15904+sourceReserve+spare) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with teletype:=world.teletype++(AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests)} keyboardCursor := by
  let childSpare := sourceReserve-(headReserve+4)+spare
  have coveredSpare : headReserve+4+childSpare=sourceReserve+spare := by dsimp [childSpare];omega
  obtain ⟨called,events0,run0,bios0,ip0,si0,sp0,pair0,regs0,saved0,tail0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_cell_head_route_keyboard_events (childReserve:=15902+headReserve+childSpare)
      world auxiliary testAuxiliary profiles haltProfile waitProfile compiled pre keyboard stub data entry (by omega) (by omega)
      (by have := pre.room.lower;omega) fetched si platform quiet
  rw [al] at bios0 pair0
  rw [fullImage_print_context_execution pre] at bios0
  have headReserveEq : 15902+headReserve+childSpare+2=15904+headReserve+childSpare := by omega
  rw [headReserveEq] at pre0
  have sourcePair : SectorLisp.X86.printRegistersOf called.bus.machine.arch=AssemblyPrinter.putCharacter registers marker := by
    change (⟨called.bus.machine.arch.regs .ax,called.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=_
    rw [pair0];exact AssemblyPrinter.put_character_same_dx marker dx
  let afterMarker : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++AssemblyPrinter.characterRequests ⟨0,2⟩ marker}
  obtain ⟨headCount,printed,eventsH,runH,biosH,ipH,spH,pairH,regsH,preH,dataH,stubH,wordsH,quietH,keyboardH⟩ :=
    headIH afterMarker called childSpare keyboardCursor pre0 data0 stub0 ⟨keyboard0.queue,keyboard0.code,keyboard0.vector,keyboard0.stub⟩ ip0 si0 sourcePair platform {quiet0 with inputs:=rfl}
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
  have tailH : SectorLisp.X86.loadWord printed.bus.machine.arch .ss (printed.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail := by
    rw [spH]
    have offset : (called.bus.machine.arch.regs .sp+2).toNat=(called.bus.machine.arch.regs .sp).toNat+2 := by
      rw [BitVec.toNat_add]
      change ((called.bus.machine.arch.regs .sp).toNat+2)%65536=(called.bus.machine.arch.regs .sp).toNat+2
      apply Nat.mod_eq_of_lt;rw [calledSp];have := pre.room.upper;omega
    exact (wordsH _ (by rw [offset];omega) (by rw [offset,calledSp];have := pre.room.upper;omega)).trans tail0
  have currentH : FullImageExecutionPre image semantic printed.bus.machine.arch limit (15904+headReserve+childSpare+2) :=
    preH.toExecutionPre (by omega)
  let afterHead : SectorLisp.X86.BiosWorld :=
    {afterMarker with teletype:=afterMarker.teletype++headRequests}
  obtain ⟨tailCount,tailState,eventsT,runT,coreT,biosT,ipT,siT,spT,axT,regsT,memoryT,segmentsT,preT,dataT,wordsT,quietT⟩ :=
    fullCompile_print_tail_dispatch_execution_bios_events afterHead testAuxiliary profiles haltProfile waitProfile
      compiled currentH dataH entryH upperH platform {quietH with inputs:=rfl}
  have tailEntry : tailState.bus.machine.arch.ip=BitVec.ofNat 16 (fullImagePrintTailTarget (SectorLisp.X86.encodePtr tail)) := by rw [ipT,tailH]
  have tailStack : tailState.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [spT,printedStack];exact BitVec.sub_add_cancel _ _
  have parentReserveEq : 15904+headReserve+childSpare+2+2=15904+sourceReserve+spare := by omega
  rw [parentReserveEq] at preT
  have observed := SectorLisp.X86.bios_execution_append bios0 (SectorLisp.X86.bios_execution_append biosH biosT)
  refine ⟨((if marker=BitVec.ofNat 8 13 then 17 else 11)+(5+(if decide (32768≤(SectorLisp.X86.encodePtr head).toNat) then 2 else 3)))+(headCount+tailCount),tailState,_,
    RunControl.steps_trans run0 (RunControl.steps_trans runH runT),?_,tailEntry,siT.trans tailH,tailStack,?_,?_,
    fun reg ax dx si sp => (regsT reg ax si sp).trans ((regsH reg ax dx si sp).trans (regs0 reg ax dx si sp)),
    preT,dataT,stubH.memory_frame memoryT,?_,{quietT with inputs:=quietT.inputs.trans (quietH.inputs.trans quiet0.inputs)},
    ⟨(keyboardH.memory_frame memoryT).queue,(keyboardH.memory_frame memoryT).code,(keyboardH.memory_frame memoryT).vector,(keyboardH.memory_frame memoryT).stub⟩⟩
  · simpa only [afterMarker,afterHead,List.append_assoc,List.append_nil,List.map_append] using observed
  · change BitVec.ofNat 8 ((tailState.bus.machine.arch.regs .ax).toNat/1)=32
    rw [axT,←SectorLisp.X86.print_replace_low printed.bus.machine.arch (32 : SectorLisp.X86.Byte)]
    exact SectorLisp.X86.readByteReg_write_same printed.bus.machine.arch .al 32
  · exact (regsT .dx (by decide) (by decide) (by decide)).trans (congrArg AssemblyPrinter.PrintRegisters.dx pairH)
  · intro offset above bounded
    exact (wordsT offset).trans ((wordsH offset (by rw [calledSp];omega) bounded).trans (words0 offset above bounded))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_list_head_keyboard_events
