import SectorLisp.X86.EvlisUniformRuntimeBios
import SectorLisp.X86.EvlisRuntimeLowerFrames
import SectorLisp.X86.EvlisTailFrames

namespace SectorLisp.X86.FirmwareAdmittedEvlisTailEntryDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original finite head semantics and
   an actual head-return post derive all resources for the tail setup.
   No prefix, successful callee trace, external SP bound or frame is assumed. -/
theorem runtime_evlis_actual_tail_entry_resources
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle : AssemblyConcrete.RuntimeEvalState} {before returned : State}
    {limit headReserve tailReserve : Nat} {head tail environment value : Ptr} {headEvents : List BiosEvent}
    (parent : RuntimeCallPre input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value headEvents)
    (post : EvlisHeadReturnPost input.eval middle.eval before returned tail value)
    (rep : RuntimeSpareRep middle returned limit) :
    EvlisTailPre middle.eval returned (evlisTailPrep3 returned) tail value ∧
    RuntimeSpareRep middle (evlisTailPrep3 returned) limit ∧
    RuntimeEvlisEntry middle (evlisTailPrep3 returned) limit tailReserve tail environment ∧
    ((evlisTailPrep3 returned).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
    (returned.regs .sp).toNat=(before.regs .sp).toNat-2 ∧
    514≤(returned.regs .sp).toNat ∧ (returned.regs .sp).toNat+3<32768 ∧
    (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [post.stack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 514≤(returned.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    have lower := floor.1
    omega
  have returnedBounded : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedFloor : limit<(returned.regs .sp).toNat-2 := by
    rw [returnedNat]
    have below := floor.2.1
    omega
  have returnedAtomic : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    rw [AssemblyConcrete.eval_atomic_fields headRun] at defined
    have below := floor.2.2 symbol car cdr defined
    rw [returnedNat]
    omega
  have returnedCs := (congrFun post.segments .cs).trans parent.cs
  have returnedSs := (congrFun post.segments .ss).trans parent.ss
  have setup := evlis_tail_entry rep.runtime.evaluation post.savedTail post.resultWord post.tailBound post.resultBound
    post.code post.entry returnedCs returnedSs returnedLower returnedUpper returnedAtomic
  have lowerFrame := evlis_tail_prep_runtime_lower_frame post.entry rep.runtime.evaluation.heap.ds returnedSs
    returnedLower returnedUpper rep.spare.bounded returnedFloor
  have tailRep := runtime_lower_frame_rep (output := middle) rep setup.2.1.representation rfl rfl lowerFrame
  have entry := evlis_tail_runtime_call_entry parent headRun tailRep post setup.2.1
  have calledNat : ((evlisTailPrep3 returned).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.2.1.stack]
    change (returned.regs .sp-BitVec.ofNat 16 2).toNat=(before.regs .sp).toNat-4
    rw [word_decrement_toNat (returned.regs .sp) 2 (by omega),returnedNat]
    have lower := floor.1
    omega
  exact ⟨setup.2.1,tailRep,entry,calledNat,returnedNat,returnedLower,returnedUpper,returnedBounded⟩

end SectorLisp.X86.FirmwareAdmittedEvlisTailEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailEntryDraft.runtime_evlis_actual_tail_entry_resources
