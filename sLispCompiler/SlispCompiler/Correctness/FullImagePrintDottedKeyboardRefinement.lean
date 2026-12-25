import SlispCompiler.Correctness.FullImagePrintRuntimeCallKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintCloseKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintMoveAlExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintListHeadKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintCharacterReentryKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintAtomBodyKeyboardEvents

/- Dotted-tail constructor: genuine249 marker, complete atom tail and close.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_dotted_keyboard_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {address tailOffset headReserve tailReserve limit : Nat} {head : Ptr} {marker : Byte}
    {registers middle tailOut : AssemblyPrinter.PrintRegisters}
    {headRequests tailRequests : List SectorLisp.X86.TeletypeRequest}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (fetched : AssemblyLisp.fetch semantic.eval (.cell address)=some (head,.atom tailOffset)) (nonzero : tailOffset≠0)
    (headIH : FullImagePrintObjectKeyboardRefinement image semantic head (AssemblyPrinter.putCharacter registers marker)
      middle headRequests headReserve limit environment profiles haltProfile waitProfile)
    (tailMeaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom tailOffset) (AssemblyPrinter.putCharacter middle 249) tailOut tailRequests tailReserve) :
    FullImagePrintListKeyboardRefinement image semantic address marker registers (AssemblyPrinter.putCharacter tailOut 41)
      (AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests++AssemblyPrinter.characterRequests ⟨0,2⟩ 249++
        tailRequests++AssemblyPrinter.characterRequests ⟨0,2⟩ 41)
      (max (headReserve+4) (tailReserve+2)) limit environment profiles haltProfile waitProfile := by
  intro world before spare keyboardCursor pre data stub keyboard entry si al dx platform quiet
  let parent := max (headReserve+4) (tailReserve+2)
  have parentLower : 4≤parent := by dsimp [parent];have := Nat.le_max_left (headReserve+4) (tailReserve+2);omega
  obtain ⟨prefixCount,dispatch,events0,run0,bios0,ip0,si0,sp0,al0,dx0,regs0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_list_head_keyboard_events world auxiliary testAuxiliary profiles haltProfile waitProfile
      compiled fetched (Nat.le_max_left _ _) headIH pre data stub keyboard entry si al dx platform quiet
  have tailBound : tailOffset<32768 := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation fetched).1.2
  have tailNat : (SectorLisp.X86.encodePtr (.atom tailOffset)).toNat=tailOffset := by
    change tailOffset%65536=tailOffset;omega
  have tailNonzero : (SectorLisp.X86.encodePtr (.atom tailOffset)==0)=false := by
    apply beq_eq_false_iff_ne.mpr
    intro equality
    have n := congrArg BitVec.toNat equality
    change tailOffset%65536=0 at n;omega
  have positive : decide (32768≤(SectorLisp.X86.encodePtr (.atom tailOffset)).toNat)=false := by
    rw [tailNat];simp only [decide_eq_false_iff_not];omega
  have at140 : dispatch.bus.machine.arch.ip=140 := by
    rw [ip0];simp only [fullImagePrintTailTarget,positive,Bool.false_eq_true,ite_false,tailNonzero];rfl
  let afterPrefix : SectorLisp.X86.BiosWorld :=
    {world with teletype:=world.teletype++(AssemblyPrinter.characterRequests ⟨0,2⟩ marker++headRequests)}
  obtain ⟨moved,eventM,runM,cpuM,coreM,biosM,archM,ipM,regsM,axM,memoryM,segmentsM,flagsM,preM,dataM,wordsM,readyM,queueM,cursorM⟩ :=
    fullCompile_print_move_al_execution_bios_events afterPrefix profiles haltProfile waitProfile compiled pre0 data0
      (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) at140 platform {quiet0 with inputs:=rfl}
  have queueMove : moved.bus.machine.prefetch.bytes=[] := by simpa only [ite_true] using queueM
  have cursorMove : moved.bus.machine.prefetch.nextOffset=moved.bus.machine.arch.ip := by
    have literal : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 142 := by simpa only [ite_true] using cursorM
    exact literal.trans ipM.symm
  have readyMove : FullImageNativeEventReady moved moved := {readyM.fresh queueMove cursorMove with inputs:=rfl}
  obtain ⟨called,eventsC,runC,cpuC,coreC,biosC,archC,ipC,spC,savedC,queueC,cursorC,worldC,inputsC,preC,dataC,boundaryC,wordsC,quietC,stubC,keyboardC⟩ :=
    fullCompile_print_runtime_call_keyboard_events (childReserve:=15902+parent+spare)
      .tail false afterPrefix profiles haltProfile waitProfile compiled preM (by change 2+(15902+parent+spare)≤15904+parent+spare;omega)
      (by change 4098≤512+(15904+parent+spare);omega) (keyboard0.memory_frame memoryM) (stub0.memory_frame memoryM) dataM ipM
      queueMove (cursorMove.trans ipM) (by intro impossible;cases impossible) platform readyMove
  have regsC (reg : SectorLisp.X86.Reg) (different : reg≠.sp) : called.bus.machine.arch.regs reg=moved.bus.machine.arch.regs reg := by
    rw [archC];exact (native_nearCall_state_frame moved.bus.machine.arch 142 167).2.2.2.2.1 reg different
  have movedSp : moved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [regsM];exact sp0
  have calledSp : (called.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [spC,movedSp];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have calledSi : called.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.atom tailOffset) := by
    rw [regsC .si (by decide),regsM];exact si0
  have calledAl : SectorLisp.X86.readByteReg called.bus.machine.arch .al=249 := by
    change BitVec.ofNat 8 ((called.bus.machine.arch.regs .ax).toNat/1)=249
    rw [regsC .ax (by decide),regsM]
    exact SectorLisp.X86.readByteReg_write_same dispatch.bus.machine.arch .al 249
  have calledDx : called.bus.machine.arch.regs .dx=middle.dx := by rw [regsC .dx (by decide),regsM];exact dx0
  have callReserveEq : 15900+parent+spare+2=15902+parent+spare := by omega
  have charPre : FullImageExecutionPre image semantic called.bus.machine.arch limit (15900+parent+spare+2) := by
    rw [callReserveEq];exact preC
  obtain ⟨body,eventsB,runB,coreB,biosB,ipB,spB,pairB,regsB,segmentsB,preB,dataB,stubB,wordsB,quietB,keyboardB⟩ :=
    fullCompile_print_character_reentry_keyboard_events afterPrefix auxiliary testAuxiliary profiles haltProfile waitProfile
      compiled charPre dataC stubC keyboardC ipC (by omega) (by rw [calledSi,tailNat];exact tailBound) platform {quietC with inputs:=rfl}
  rw [callReserveEq] at preB
  have markerNotCr : (249 : SectorLisp.X86.Byte)≠BitVec.ofNat 8 13 := by decide
  rw [calledAl,fullImage_print_context_execution preC] at biosB
  simp only [ite_eq_right markerNotCr] at biosB
  rw [calledAl] at pairB
  have sourcePair : SectorLisp.X86.printRegistersOf body.bus.machine.arch=AssemblyPrinter.putCharacter middle 249 := by
    change (⟨body.bus.machine.arch.regs .ax,body.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=_
    rw [pairB];exact AssemblyPrinter.put_character_same_dx 249 calledDx
  have actualTail : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom tailOffset) (SectorLisp.X86.printRegistersOf body.bus.machine.arch) tailOut tailRequests tailReserve := by
    rw [sourcePair];exact tailMeaning
  let afterDot : SectorLisp.X86.BiosWorld :=
    {afterPrefix with teletype:=afterPrefix.teletype++AssemblyPrinter.characterRequests ⟨0,2⟩ 249}
  obtain ⟨tailCount,printed,eventsT,runT,coreT,biosT,ipT,spT,pairT,regsT,segmentsT,preT,dataT,stubT,wordsT,quietT,keyboardT⟩ :=
    fullCompile_print_atom_body_keyboard_events afterDot auxiliary testAuxiliary profiles haltProfile waitProfile
      compiled preB dataB stubB ⟨keyboardB.queue,keyboardB.code,keyboardB.vector,keyboardB.stub⟩ actualTail (by omega) ipB ((regsB .si (by decide) (by decide) (by decide)).trans calledSi)
      platform {quietB with inputs:=rfl}
  have bodySp : body.bus.machine.arch.regs .sp=called.bus.machine.arch.regs .sp := spB
  have printedStack : printed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [spT,bodySp,spC,movedSp];exact BitVec.sub_add_cancel _ _
  have at145 : printed.bus.machine.arch.ip=145 := by
    rw [ipT,bodySp];exact (wordsB _ (Nat.le_refl _) preC.room.upper).trans savedC
  have parentReserveEq : 15902+parent+spare+2=15904+parent+spare := by omega
  rw [parentReserveEq] at preT
  have closePre : FullImageExecutionPre image semantic printed.bus.machine.arch limit (15904+parent+spare) :=
    preT.toExecutionPre (by rw [printedStack];exact pre.room.upper)
  let afterTail : SectorLisp.X86.BiosWorld := {afterDot with teletype:=afterDot.teletype++tailRequests}
  obtain ⟨final,eventsF,runF,coreF,biosF,ipF,spF,pairF,regsF,segmentsF,preF,dataF,stubF,wordsF,quietF,keyboardF⟩ :=
    fullCompile_print_close_keyboard_events afterTail auxiliary profiles haltProfile waitProfile compiled closePre dataT
      stubT keyboardT at145 (by omega) platform {quietT with inputs:=rfl}
  have originalWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord printed.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (wordsT offset (by rw [bodySp,calledSp];omega) bounded).trans
      ((wordsB offset (by rw [calledSp];omega) bounded).trans
        ((wordsC offset (by rw [movedSp];exact above) bounded).trans ((wordsM offset).trans (words0 offset above bounded))))
  have regsMove (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) : moved.bus.machine.arch.regs reg=dispatch.bus.machine.arch.regs reg := by
    rw [regsM];exact SectorLisp.X86.writeByteReg_other_word _ .al _ reg notAx
  have observed := SectorLisp.X86.bios_execution_append bios0 (SectorLisp.X86.bios_execution_append biosM
    (SectorLisp.X86.bios_execution_append biosC (SectorLisp.X86.bios_execution_append biosB (SectorLisp.X86.bios_execution_append biosT biosF))))
  refine ⟨prefixCount+(1+(1+(16+(tailCount+9)))),final,_,RunControl.steps_trans run0
    (RunControl.steps_trans (.next runM (.refl _)) (RunControl.steps_trans runC (RunControl.steps_trans runB (RunControl.steps_trans runT runF)))),?_,?_,?_,?_,
    ?_,preF,dataF,stubF,?_,{quietF with inputs:=quietF.inputs.trans (quietT.inputs.trans (quietB.inputs.trans (quietC.inputs.trans (readyM.inputs.trans quiet0.inputs))))},
    ⟨keyboardF.queue,keyboardF.code,keyboardF.vector,keyboardF.stub⟩⟩
  · have closeRequests : AssemblyPrinter.characterRequests ⟨0,2⟩ (41 : SectorLisp.X86.Byte)=[(⟨41,0,2⟩ : SectorLisp.X86.TeletypeRequest)] := rfl
    rw [closeRequests]
    simpa only [afterPrefix,afterDot,afterTail,List.nil_append,List.append_assoc,List.map_append,List.map_cons,List.map_nil] using observed
  · rw [ipF,printedStack];exact originalWords _ (Nat.le_refl _) pre.room.upper
  · rw [spF,printedStack]
  · rw [pairF];exact AssemblyPrinter.put_character_same_dx 41 (congrArg AssemblyPrinter.PrintRegisters.dx pairT)
  · intro reg ax dx si sp
    exact (regsF reg ax dx sp).trans ((regsT reg ax dx si sp).trans ((regsB reg ax dx sp).trans
      ((regsC reg sp).trans ((regsMove reg ax).trans (regs0 reg ax dx si sp)))))
  · intro offset above bounded
    exact (wordsF offset (by rw [printedStack];exact above) bounded).trans (originalWords offset above bounded)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_dotted_keyboard_refinement
