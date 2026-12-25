import SlispCompiler.Correctness.FullImageReaderOrdinaryReturnContract
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Eliminate a constructed ordinary head return (or the genuine head IH).
   Its actual RET restores the parent's reserve and current caller room;
   no extra caller32766 upper bound. Aided by Muse Spark and Codex. -/
theorem fullImage_reader_ordinary_head_reenter
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {image : Image} {parentSemantic : AssemblyConcrete.RuntimeEvalState}
    {source headState : AssemblyReader.ReaderState} {head : Ptr} {headEvents : List SectorLisp.X86.BiosEvent}
    {parent before : InputControl.State Memory} {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (parentPre : FullImageExecutionPre image parentSemantic parent.bus.machine.arch limit reserve)
    (covered : 2≤reserve)
    (sp : before.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp-2)
    (saved : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=298)
    (returned : FullImageReaderOrdinaryReturn image source headState head headEvents profiles haltProfile waitProfile environment before limit (reserve-2)) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (cursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world headState.eval.world headEvents ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput headState) final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch headState.eval.world cursor ∧
      final.bus.machine.arch.ip=298 ∧ final.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=headState.pending ∧ final.bus.machine.arch.regs .bp=headState.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,count,cursor,run,core,bios,pre,keyboard,ip,finalSp,ax,dl,bp,boundary,buffer,words,quiet⟩ := returned
  have exactSp : final.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp := by
    rw [finalSp,sp];exact BitVec.sub_add_cancel _ _
  have reserveEq : reserve-2+2=reserve := Nat.sub_add_cancel covered
  rw [reserveEq] at pre
  have current := pre.toExecutionPre (by rw [exactSp];exact parentPre.room.upper)
  exact ⟨final,events,count,cursor,run,core,bios,current,keyboard,ip.trans saved,exactSp,ax,dl,bp,boundary,buffer,words,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_reader_ordinary_head_reenter
