import SectorLisp.X86.EvlisObservedTailEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- After the previously derived actual head return, split the original
trace at recursive tail Evlis's first caller return. Its uniform observed IH
proves return239, the saved head value, full spare and semantic event/world
prefix. The original caller-guarded remainder for Cons is retained. Child
entry and its actual prefix post remain available for subsequent semantic
invariant and allocation proofs. The tail IH is a mutual-recursion duty. -/
theorem runtime_evlis_observed_tail_return
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {before headReturned actual : State}
    {limit headReserve tailReserve count : Nat} {head tail environment value tailValues : Ptr}
    {headEvents secondEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeCallPre input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value headEvents)
    (headPost : EvlisHeadReturnPost input.eval middle.eval before headReturned tail value)
    (headRep : RuntimeSpareRep middle headReturned limit)
    (invariant : RuntimeRecursiveInvariant middle)
    (tailIH : RuntimeEvlisObservedGoal middle final limit tailReserve tail environment tailValues secondEvents)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count headReturned actual middle.eval.world after actualEvents) :
    ∃ tailCount remaining tailReturned tailEvents,
      count=3+tailCount+remaining ∧ actualEvents=secondEvents++tailEvents ∧
      BiosExecutionUntil
        (fun current => ((evlisTailPrep3 headReturned).regs .sp).toNat<(current.regs .sp).toNat)
        tailCount (evlisTailPrep3 headReturned) tailReturned middle.eval.world final.eval.world secondEvents ∧
      BiosExecutionPrefix
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        tailCount (evlisTailPrep3 headReturned) tailReturned middle.eval.world final.eval.world secondEvents ∧
      BiosExecutionUntil
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining tailReturned actual final.eval.world after tailEvents ∧
      EvlisRemainderReturnPost middle.eval final.eval headReturned tailReturned value tailValues ∧
      RuntimeSpareRep final tailReturned limit ∧
      EvlisTailPre middle.eval headReturned (evlisTailPrep3 headReturned) tail value ∧
      RuntimeEvlisEntry middle (evlisTailPrep3 headReturned) limit tailReserve tail environment := by
  obtain ⟨suffixCount,prefixCost,suffix,setup,childEntry⟩ := runtime_evlis_observed_tail_entry
    parent headRun headPost headRep (Nat.le_refl _) (fun current below crossed => by omega) observed
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (headReturned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [headPost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 514≤(headReturned.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have returnedUpper : (headReturned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    have lower := floor.1
    omega
  have calledNat : ((evlisTailPrep3 headReturned).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.stack]
    change (headReturned.regs .sp - BitVec.ofNat 16 2).toNat = (before.regs .sp).toNat - 4
    rw [word_decrement_toNat (headReturned.regs .sp) 2 (by omega),returnedNat]
    omega
  have endpoint : ((evlisTailPrep3 headReturned).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped observed
    rw [calledNat]
    omega
  obtain ⟨tailCount,remaining,tailReturned,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut
      (cut := fun current => ((evlisTailPrep3 headReturned).regs .sp).toNat<(current.regs .sp).toNat)
      suffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,actualCpu,actualBios⟩ :=
    tailIH (evlisTailPrep3 headReturned) childEntry invariant tailCount tailReturned next prefixEvents first
  have returnedPost := evlis_remainder_return_bridge setup callee headPost.entry
    ((congrFun headPost.segments .ss).trans parent.ss) returnedLower returnedUpper
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last
  rw [eventSound] at eventOrder
  exact ⟨tailCount,remaining,tailReturned,tailEvents,by omega,eventOrder,first,guarded,last,
    returnedPost,represented,setup,childEntry⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evlis_observed_tail_return
