import SlispCompiler.Correctness.FullImageReaderOrdinaryReturnContract
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- An ordinary tail return restores reserve-2 and exposes the actual saved
   head at SS:SP, entering original302. The parent's original upper bound
   permits32766, without a stronger return-room assumption.
   Aided by Muse Spark and Codex. -/
theorem fullImage_reader_ordinary_tail_reenter
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {image : Image} {parentSemantic : AssemblyConcrete.RuntimeEvalState}
    {source tailState : AssemblyReader.ReaderState} {head tail : Ptr} {tailEvents : List SectorLisp.X86.BiosEvent}
    {parent before : InputControl.State Memory} {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (parentPre : FullImageExecutionPre image parentSemantic parent.bus.machine.arch limit reserve)
    (covered : 4≤reserve)
    (sp : before.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp-4)
    (saved : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=302)
    (savedHead : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr head)
    (returned : FullImageReaderOrdinaryReturn image source tailState tail tailEvents profiles haltProfile waitProfile environment before limit (reserve-4)) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (cursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world tailState.eval.world tailEvents ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput tailState) final.bus.machine.arch limit (reserve-2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch tailState.eval.world cursor ∧
      final.bus.machine.arch.ip=302 ∧ final.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr head ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=tailState.pending ∧ final.bus.machine.arch.regs .bp=tailState.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,count,cursor,run,core,bios,pre,keyboard,ip,finalSp,ax,dl,bp,boundary,buffer,words,quiet⟩ := returned
  have shift (value : Word) : value-4+2=value-2 := by bv_decide
  have exactSp : final.bus.machine.arch.regs .sp=parent.bus.machine.arch.regs .sp-2 := by rw [finalSp,sp,shift]
  have reserveEq : reserve-4+2=reserve-2 := by omega
  rw [reserveEq] at pre
  have lower : 4≤(parent.bus.machine.arch.regs .sp).toNat := by have := parentPre.room.lower;omega
  have upper : (final.bus.machine.arch.regs .sp).toNat+1<32768 := by
    rw [exactSp];change (parent.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat+1<32768
    rw [SectorLisp.X86.word_decrement_toNat _ 2 (by omega)];have := parentPre.room.upper;omega
  have current := pre.toExecutionPre upper
  have offsetEq : before.bus.machine.arch.regs .sp+2=parent.bus.machine.arch.regs .sp-2 := by rw [sp,shift]
  have above : (before.bus.machine.arch.regs .sp).toNat≤(before.bus.machine.arch.regs .sp+2).toNat := by
    rw [offsetEq,sp]
    change (parent.bus.machine.arch.regs .sp-BitVec.ofNat 16 4).toNat≤(parent.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat
    rw [SectorLisp.X86.word_decrement_toNat _ 4 lower,SectorLisp.X86.word_decrement_toNat _ 2 (by omega)];omega
  have bound : (before.bus.machine.arch.regs .sp+2).toNat+1<32768 := by rw [offsetEq,←exactSp];exact upper
  have headWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr head := by
    rw [exactSp,←offsetEq];exact (words _ above bound).trans savedHead
  exact ⟨final,events,count,cursor,run,core,bios,current,keyboard,ip.trans saved,exactSp,ax,headWord,dl,bp,boundary,buffer,words,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_reader_ordinary_tail_reenter
