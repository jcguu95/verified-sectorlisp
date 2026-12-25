import SlispCompiler.Correctness.FullImageReaderOrdinaryHeadReentry
import SlispCompiler.Correctness.FullImageListTailBudgetNativeSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Compose a constructed ordinary head return (or genuine induction duty)
   with actual298/299/288/native8 tail entry in the same state. This lemma
   does not assert the still-open general head induction.
   Aided by Muse Spark and Codex. -/
theorem fullImage_reader_head_tail_native_entry
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {parentSemantic : AssemblyConcrete.RuntimeEvalState}
    {source headState : AssemblyReader.ReaderState} {head : Ptr} {headEvents : List SectorLisp.X86.BiosEvent}
    {parent before : InputControl.State Memory} {limit reserve tailBudget : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (parentPre : FullImageExecutionPre image parentSemantic parent.bus.machine.arch limit reserve)
    (covered : 4+tailBudget≤reserve)
    (sp : before.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp-2)
    (saved : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=298)
    (boundary : SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord parent.bus.machine.arch .ds 0xfffc)
    (safe : (SectorLisp.X86.loadWord parent.bus.machine.arch .ds 0xfffc).toNat+4+tailBudget≤(parent.bus.machine.arch.regs .sp).toNat)
    (returned : FullImageReaderOrdinaryReturn image source headState head headEvents profiles haltProfile waitProfile environment before limit (reserve-2))
    (platform : environment.platform=OperandBus.ramPlatform) :
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (cursor : Word),
      lookupLabel image.labels 8=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world headState.eval.world headEvents ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput headState) final.bus.machine.arch limit (reserve-4) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch headState.eval.world cursor ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧ final.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=302 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr head ∧
      (SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc).toNat+tailBudget≤(final.bus.machine.arch.regs .sp).toNat ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=headState.pending ∧ final.bus.machine.arch.regs .bp=headState.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord parent.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(parent.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headRunEvents,headCount,middleCursor,headRun,headCore,headBios,middlePre,middleKeyboard,middleIp,
    middleSp,middleAx,middleDl,middleBp,middleBoundary,middleBuffer,middleWords,middleQuiet⟩ :=
    fullImage_reader_ordinary_head_reenter profiles haltProfile waitProfile parentPre (by omega) sp saved returned
  have middleSafe : (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc).toNat+4+tailBudget≤(middle.bus.machine.arch.regs .sp).toNat := by
    rw [middleBoundary,boundary,middleSp];exact safe
  obtain ⟨target,final,tailEvents,found,tailRun,tailCore,tailBios,finalIp,finalSp,returnSaved,headSaved,registers,finalPre,
    finalSafe,finalKeyboard,finalBuffer,finalBoundary,finalWords,finalQuiet⟩ :=
    fullCompile_list_tail_budget_native_source_events _ profiles haltProfile waitProfile compiled middlePre middleKeyboard
      (childReserve:=reserve-4) (tailBudget:=tailBudget) (by omega) middleIp middleSafe platform {middleQuiet with inputs:=rfl}
  have lower : 2≤(parent.bus.machine.arch.regs .sp).toNat := by have := parentPre.room.lower;omega
  have words (offset : Word) (above : (parent.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have beforeAbove : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat := by
      rw [sp];change (parent.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat≤offset.toNat
      rw [SectorLisp.X86.word_decrement_toNat _ 2 lower];omega
    exact (finalWords offset (by rw [middleSp];exact above) bound).trans (middleWords offset beforeAbove bound)
  have dl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=headState.pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,registers .dx (by decide)]
    exact middleDl
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  simp only [List.append_nil] at bios
  exact ⟨target,final,headRunEvents++tailEvents,headCount+6,middleCursor,found,RunControl.steps_trans headRun tailRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalKeyboard,finalIp,
    by rw [finalSp,middleSp],returnSaved,headSaved.trans middleAx,finalSafe,dl,(registers .bp (by decide)).trans middleBp,
    finalBoundary.trans (middleBoundary.trans boundary),finalBuffer.trans middleBuffer,words,
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_reader_head_tail_native_entry
