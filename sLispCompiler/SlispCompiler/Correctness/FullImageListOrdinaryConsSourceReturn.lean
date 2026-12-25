import SlispCompiler.Correctness.FullImageListOrdinaryChildrenReturn
import SlispCompiler.Correctness.FullImageListConsOrdinaryReturn
import SlispCompiler.Correctness.FullImageReaderSourceHeadPointer
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144
/- Original nonclosing ListStack source head/tail duties compose with the same
   ordinary302/POP/patch/native Cons return. Pointer, stack and heap bounds
   follow original source frames and whole resources. Uniform child duties
   remain explicit until the mutual reader induction is discharged.
   Aided by Muse Spark and Codex. -/
private theorem source_list_cons_tail_pointer {context : AssemblyReader.ReaderContext}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List SectorLisp.X86.BiosEvent}
    (run : AssemblyReader.ReadList context source finalState value events) :
    SectorLisp.X86.PtrInHeap finalState.eval.data.next value := by
  cases run with
  | nil observed closing => change (0 : Nat)<32768;decide
  | cons observed nonclosing headRun tailRun => change _<_+1;omega

theorem fullCompile_list_ordinary_cons_source_return
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source headState tailState : AssemblyReader.ReaderState}
    {result : SectorLisp.X86.TokenScanResult} {head tail : Ptr}
    {headEvents tailEvents : List SectorLisp.X86.BiosEvent} {headBudget tailBudget : Nat}
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.scanToken source.pending [] source.eval.world.keys=some result)
    (nonclosing : result.token≠[41])
    (sourceHead : AssemblyReader.ObjectStack fullImageReaderContext result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget)
    (sourceTail : AssemblyReader.ListStack fullImageReaderContext headState tailState tail tailEvents tailBudget)
    (headContract : FullImageObjectOrdinaryReturnContract image result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget)
    (tailContract : FullImageListOrdinaryReturnContract image headState tailState tail tailEvents tailBudget)
    (pre : FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor)
    (covered : AssemblyReader.listStackBudget headBudget tailBudget≤reserve)
    (pending : SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending)
    (found : lookupLabel image.labels 8=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+
      AssemblyReader.listStackBudget headBudget tailBudget≤(before.bus.machine.arch.regs .sp).toNat)
    (scratchRoom : 32768+4*(tailState.eval.data.next+1)+source.eval.world.keys.length+2<65534)
    (bufferRoom : 32768+4*(tailState.eval.data.next+1)+source.eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (capacity : tailState.eval.data.next+1<8192)
    (room : tailState.finish≤image.layout.symbolLimit) (within : tailState.finish≤limit)
    (fields : ∀ symbol car cdr,source.eval.atomicFields symbol=some (car,cdr) → symbol+3<source.finish)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageReaderOrdinaryReturn image source (AssemblyReader.allocState tailState head tail)
      (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents fullImageReaderContext source result++headEvents++tailEvents)
      profiles haltProfile waitProfile environment before limit reserve := by
  have budgets := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  obtain ⟨middle,prefixEvents,prefixCount,cursor,prefixRun,prefixCore,prefixBios,middlePre,middleKeyboard,
    middleIp,middleSp,middleAx,middleHead,middleDl,middleBp,middleBoundary,middleBuffer,middleWords,middleQuiet⟩ :=
    fullCompile_list_ordinary_children_return auxiliary profiles haltProfile waitProfile compiled observed nonclosing
      sourceHead sourceTail headContract tailContract pre keyboard covered pending found entry safe scratchRoom bufferRoom
      capacity room within fields platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have h:=pre.room.lower;omega
  have middleNat : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [middleSp]
    change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat=_
    exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have upper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [middleNat];have h:=pre.room.upper;omega
  have stackSafe : (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc).toNat≤(middle.bus.machine.arch.regs .sp).toNat := by
    rw [middleBoundary,middleNat];have h:=budgets.1;change 16≤AssemblyReader.listStackBudget headBudget tailBudget at h;omega
  have frontier : (middle.bus.machine.arch.regs .cx).toNat=32768+4*tailState.eval.data.next := by
    rw [middlePre.representation.runtime.evaluation.heap.frontier]
    exact SectorLisp.X86.encodeCell_toNat (by change tailState.eval.data.next<8192;omega)
  have heapSafe : (middle.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [frontier,middleBuffer];omega
  have headBound := fullImage_reader_source_head_pointer pre sourceHead
  have tailSource := AssemblyReader.list_stack_semantics sourceTail
  have retainedHead := AssemblyReader.read_list_retained_pointer tailSource headBound
  have retainedTail := source_list_cons_tail_pointer tailSource
  obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastPre,lastKeyboard,lastIp,ax,sp,dx,bp,segments,words,highWords,lastQuiet⟩ :=
    fullCompile_list_cons_ordinary_return tailState.eval.world profiles haltProfile waitProfile compiled middlePre middleKeyboard
      middleIp upper middleHead middleAx capacity retainedHead retainedTail stackSafe heapSafe
      platform {middleQuiet with inputs:=rfl}
  have finalIp : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [lastIp,middleSp,BitVec.sub_add_cancel]
    exact middleWords _ (Nat.le_refl _) pre.room.upper
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [sp,middleSp,show (4 : Word)=2+2 by rfl,←BitVec.add_assoc,BitVec.sub_add_cancel]
  have dl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=tailState.pending := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,dx] using middleDl
  have bios := SectorLisp.X86.bios_execution_append prefixBios lastBios
  simp only [List.append_nil] at bios
  have outPre : FullImageReturnedExecutionPre image (AssemblyConcrete.readerOutput (AssemblyReader.allocState tailState head tail))
      final.bus.machine.arch limit (reserve+2) := by
    change FullImageReturnedExecutionPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.readerOutput tailState) head tail)
      final.bus.machine.arch limit (reserve+2)
    have release : reserve-2+4=reserve+2 := by have h:=budgets.1;change 16≤AssemblyReader.listStackBudget headBudget tailBudget at h;omega
    rw [release] at lastPre
    exact lastPre
  exact ⟨final,prefixEvents++lastEvents,prefixCount+16,cursor,RunControl.steps_trans prefixRun lastRun,
    fullImageGcArchitectureCore_steps_trans prefixCore lastCore,bios,outPre,lastKeyboard,finalIp,finalSp,ax,dl,
    bp.trans middleBp,(highWords 0xfffc (by decide) (by decide)).trans middleBoundary,
    (highWords 0xfffe (by decide) (by decide)).trans middleBuffer,
    fun offset above bounded => (words offset bounded).trans (middleWords offset above bounded),
    {lastQuiet with inputs:=lastQuiet.inputs.trans middleQuiet.inputs}⟩

/-- Original nonclosing constructor supplies the uniform ordinary list return
contract from its two actual source induction duties. -/
theorem fullCompile_list_ordinary_cons_return_contract {text : String} {image : Image}
    {source headState tailState : AssemblyReader.ReaderState} {result : SectorLisp.X86.TokenScanResult}
    {head tail : Ptr} {headEvents tailEvents : List SectorLisp.X86.BiosEvent} {headBudget tailBudget : Nat}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.scanToken source.pending [] source.eval.world.keys=some result)
    (nonclosing : result.token≠[41])
    (sourceHead : AssemblyReader.ObjectStack fullImageReaderContext result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget)
    (sourceTail : AssemblyReader.ListStack fullImageReaderContext headState tailState tail tailEvents tailBudget)
    (headContract : FullImageObjectOrdinaryReturnContract image result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget)
    (tailContract : FullImageListOrdinaryReturnContract image headState tailState tail tailEvents tailBudget) :
    FullImageListOrdinaryReturnContract image source (AssemblyReader.allocState tailState head tail)
      (.cell tailState.eval.data.next) (AssemblyReader.scanEvents fullImageReaderContext source result++headEvents++tailEvents)
      (AssemblyReader.listStackBudget headBudget tailBudget) := by
  intro auxiliary profiles haltProfile waitProfile before limit reserve target cursor environment
    pre keyboard covered pending found entry safe scratchRoom bufferRoom capacity room within fields platform quiet
  exact fullCompile_list_ordinary_cons_source_return auxiliary profiles haltProfile waitProfile compiled observed nonclosing
    sourceHead sourceTail headContract tailContract pre keyboard covered pending found entry safe scratchRoom bufferRoom
    capacity room within fields platform quiet
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_ordinary_cons_source_return

#print axioms SlispCompiler.Correctness.fullCompile_list_ordinary_cons_return_contract
