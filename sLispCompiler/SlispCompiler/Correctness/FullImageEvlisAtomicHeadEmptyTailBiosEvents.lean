import SlispCompiler.Correctness.FullImageEvlisAtomicHeadTailBiosEvents
import SlispCompiler.Correctness.FullImageEvlisNilBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- The actual finite atom head and NIL tail both execute and return; true239
and saved head are derived for the real POP/Cons continuation, with no child
history premise. Allocation/Cons is a separate remaining source obligation. -/
theorem fullCompile_evlis_atomic_head_empty_tail_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve symbol : Nat} {localEnvironment items headValue : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (covered : 6+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (cell : AssemblyLisp.fetch semantic.eval items=some (.atom symbol,.atom 0))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (itemsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next items) (nonNil : items≠.atom 0)
    (source : AssemblyConcrete.Eval reader printer semantic (.atom symbol) localEnvironment output headValue observations)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final headCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (12+headCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (12+headCount) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      output=semantic ∧ observations=[] ∧
      AssemblyConcrete.Evlis reader printer output (.atom 0) localEnvironment output (.atom 0) [] ∧
      final.bus.machine.arch.ip=239 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr headValue ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next headValue ∧
      (final.bus.machine.arch.regs .sp).toNat+3<32768 ∧
      FullImageCallPre image output final.bus.machine.arch limit (childReserve+2) localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headCount,headEvents,headRun,headCore,headBios,outputEq,obsEq,headIP,headDI,tailBound,headAX,headBound,headSP,returnWord,savedHead,headCommon,headData,headWords,headQuiet⟩ :=
    fullCompile_evlis_atomic_head_tail_bios_events (childReserve:=childReserve) biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled pre data entry
      covered nativeReserve cell itemsWord itemsBound nonNil source platform quiet
  have stack : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by rw [headSP];simp only [BitVec.sub_sub];rfl
  have number : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [stack];have h : (before.bus.machine.arch.regs .sp-4).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
      simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 4 (by have := pre.room.lower;omega)
    exact h
  have upper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [number];have := pre.room.lower;have := pre.room.upper;omega
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,tailArch,tailSource,ax,ip,sp,common,loaded,tailWords,tailQuiet⟩ :=
    fullCompile_evlis_nil4_bios_events (readerContext:=reader) (printContext:=printer) biosWorld auxiliary profiles haltProfile waitProfile compiled headCommon headData headIP headDI
      upper platform {headQuiet with inputs:=rfl}
  have outIP : final.bus.machine.arch.ip=239 := ip.trans returnWord
  have outSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [sp,stack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have outSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr headValue := by
    rw [sp];exact (tailWords _).trans savedHead
  have outUpper : (final.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [outSP];have h : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
      simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 (by have := pre.room.lower;omega)
    rw [h];have := pre.room.lower;have := pre.room.upper;omega
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (tailWords offset).trans (headWords offset above bounded)
  have core : SectorLisp.X86.ArchitectureCore.Steps (12+headCount) before.bus.machine.arch final.bus.machine.arch := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using fullImageGcArchitectureCore_steps_trans headCore tailCore
  have bios : SectorLisp.X86.BiosExecution (12+headCount) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,headCount,_,RunControl.steps_trans headRun tailRun,core,bios,outputEq,obsEq,tailSource,outIP,ax,outSP,outSaved,headBound,outUpper,common,loaded,callers,
    {tailQuiet with inputs:=tailQuiet.inputs.trans headQuiet.inputs}⟩
end SlispCompiler.Correctness
