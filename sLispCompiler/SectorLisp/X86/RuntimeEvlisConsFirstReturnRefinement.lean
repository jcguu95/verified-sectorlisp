import SectorLisp.X86.RuntimeEvlisConsObserved
import SectorLisp.X86.RuntimeEvlisNilFirstReturnRefinement
import SectorLisp.X86.RuntimeNilFirstReturnRefinement

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Initial typed fetch and complete concrete head Eval derive the sibling
invariant without assuming any successful machine execution. Both head and
environment pointer bounds come from the represented initial input; heap,
name and atomic preservation are established by the semantic derivation. -/
theorem runtime_evlis_head_semantic_invariant
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {items head tail environment value : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit reserve items environment)
    (invariant : RuntimeRecursiveInvariant input)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value events) :
    RuntimeRecursiveInvariant middle := by
  have headBound := (assembly_fetch_words parent.representation.runtime.evaluation itemsCell).1.1
  have heap := AssemblyConcrete.eval_heap_invariant input.eval.data.next headRun invariant.valid
    (ptr_in_heap_old headBound) (ptr_in_heap_old parent.environmentBound) (Nat.le_refl _)
    (runtime_rep_atomic_below parent.representation.runtime)
  exact runtime_recursive_invariant_transport invariant heap.1 (eval_name_frame headRun).1 (eval_atomic_fields headRun)

/-- The nonempty Evlis constructor lifts uniform child first-return existence
and observed correctness into the common constructive Evlis goal. Actual
prefixes derive the recursive entries inside the forward composition; the
initial typed fetch derives the sibling invariant. A constructed complete
execution supplies a first stop, whose full post and exact effects follow
from the common observed theorem. Capacity is explicit and all four uniform
IHs remain mutual-recursion duties; no child endpoint/count oracle is input. -/
theorem runtime_evlis_cons_first_return_goal_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0) (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (tailRun : AssemblyConcrete.Evlis readerContext printContext middle tail environment final tailValues secondEvents)
    (capacity : final.eval.data.next+1<8192)
    (headExists : RuntimeEvalFirstReturnGoal input middle limit headReserve head environment value firstEvents)
    (headObserved : RuntimeEvalObservedGoal input middle limit headReserve head environment value firstEvents)
    (tailExists : RuntimeEvlisFirstReturnGoal middle final limit tailReserve tail environment tailValues secondEvents)
    (tailObserved : RuntimeEvlisObservedGoal middle final limit tailReserve tail environment tailValues secondEvents) :
    RuntimeEvlisFirstReturnGoal input (runtimeAlloc final value tailValues) limit
      (evlisStackReserve headReserve tailReserve) items environment (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  intro before parent invariant
  have middleInvariant := runtime_evlis_head_semantic_invariant parent invariant itemsCell headRun
  have headMachine : ∀ child : State, RuntimeEvalEntry input child limit headReserve head environment →
      ∃ childCount returned, BiosExecution childCount child returned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval child returned value ∧ RuntimeSpareRep middle returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := headExists child entry invariant
    exact ⟨childCount,returned,bios,post,rep⟩
  have tailMachine : ∀ child : State, RuntimeEvlisEntry middle child limit tailReserve tail environment →
      ∃ childCount returned, BiosExecution childCount child returned middle.eval.world final.eval.world secondEvents ∧
        EvlisProcedurePost middle.eval final.eval child returned tailValues ∧ RuntimeSpareRep final returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := tailExists child entry middleInvariant
    exact ⟨childCount,returned,bios,post,rep⟩
  obtain ⟨headCount,tailCount,expected,complete,fullPost,fullRep,semanticRun⟩ :=
    evlis_uniform_runtime_cons_bios_of_callees parent itemsCell nonNil capacity headRun tailRun headMachine tailMachine
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat<((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  obtain ⟨actualCount,actual,next,actualEvents,bound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) complete crossed
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_evlis_cons_observed_goal_of_callees nonNil itemsCell headRun capacity headObserved tailObserved
      before parent invariant actualCount actual next actualEvents first
  rw [worldSound,eventSound] at first actualBios
  exact ⟨actualCount,actual,first,post,rep,actualCpu,actualBios⟩

/-- Pair both common goals for the nonempty constructor. The paired uniform
Eval/Evlis IHs have the same initial entries and invariant as the parent goals
and must be discharged by the full semantic mutual recursor. -/
theorem runtime_evlis_cons_first_return_refines_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0) (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (tailRun : AssemblyConcrete.Evlis readerContext printContext middle tail environment final tailValues secondEvents)
    (capacity : final.eval.data.next+1<8192)
    (headPair : RuntimeEvalFirstReturnGoal input middle limit headReserve head environment value firstEvents ∧
      RuntimeEvalObservedGoal input middle limit headReserve head environment value firstEvents)
    (tailPair : RuntimeEvlisFirstReturnGoal middle final limit tailReserve tail environment tailValues secondEvents ∧
      RuntimeEvlisObservedGoal middle final limit tailReserve tail environment tailValues secondEvents) :
    RuntimeEvlisFirstReturnGoal input (runtimeAlloc final value tailValues) limit
      (evlisStackReserve headReserve tailReserve) items environment (.cell final.eval.data.next) (firstEvents++secondEvents) ∧
    RuntimeEvlisObservedGoal input (runtimeAlloc final value tailValues) limit
      (evlisStackReserve headReserve tailReserve) items environment (.cell final.eval.data.next) (firstEvents++secondEvents) :=
  ⟨runtime_evlis_cons_first_return_goal_of_callees nonNil itemsCell headRun tailRun capacity headPair.1 headPair.2 tailPair.1 tailPair.2,
    runtime_evlis_cons_observed_goal_of_callees nonNil itemsCell headRun capacity headPair.2 tailPair.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evlis_head_semantic_invariant
#print axioms SectorLisp.X86.runtime_evlis_cons_first_return_goal_of_callees
#print axioms SectorLisp.X86.runtime_evlis_cons_first_return_refines_of_callees
