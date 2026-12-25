import SectorLisp.X86.RuntimeEvalApplicationObserved
import SectorLisp.X86.RuntimeNilFirstReturnRefinement
import SectorLisp.X86.RuntimeEvlisNilFirstReturnRefinement
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Initial application typed fetch provides a live argument-list pointer.
Complete concrete Evlis semantics derive the sibling Apply invariant directly
from the initial represented heap/environment, without a successful child
machine execution, chosen endpoint or supplied middle invariant. -/
theorem runtime_application_evlis_semantic_invariant
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle : AssemblyConcrete.RuntimeEvalState} {before : State} {limit reserve address : Nat}
    {function arguments environment values : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit reserve (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (run : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values events) :
    RuntimeRecursiveInvariant middle := by
  have argumentsBound := (assembly_fetch_words parent.representation.runtime.evaluation cell).1.2
  have heap := AssemblyConcrete.evlis_heap_invariant input.eval.data.next run invariant.valid
    (ptr_in_heap_old argumentsBound) (ptr_in_heap_old parent.environmentBound) (Nat.le_refl _)
    (runtime_rep_atomic_below parent.representation.runtime)
  exact runtime_recursive_invariant_transport invariant heap.1
    (AssemblyConcrete.evlis_name_frame run).1 (AssemblyConcrete.evlis_atomic_fields run)

/-- Ordinary application constructs a finite complete actual machine run
from uniform child first-return existence IHs. Initial typed fetch derives
the middle invariant; semantic GC fit/capacity and parent room derive the
collector's local resources independently of machine completion. Actual first
stop extraction is followed by the common observed theorem, yielding the
original caller post, full names/spare and exact joined BIOS events/world.
The four uniform IHs remain duties for the full mutual semantic recursor. -/
theorem runtime_eval_application_first_return_goal_of_callees {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisExists : RuntimeEvlisFirstReturnGoal input middle limit evlisReserve arguments environment values firstEvents)
    (evlisObserved : RuntimeEvlisObservedGoal input middle limit evlisReserve arguments environment values firstEvents)
    (applyExists : RuntimeApplyFirstReturnGoal middle current limit applyReserve function values environment result secondEvents)
    (applyObserved : RuntimeApplyObservedGoal middle current limit applyReserve function values environment result secondEvents) :
    RuntimeEvalFirstReturnGoal input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) := by
  intro before parent invariant
  have middleInvariant := runtime_application_evlis_semantic_invariant parent invariant cell evlisRun
  have evlisMachine : ∀ child : State,
      RuntimeEvlisEntry input child limit evlisReserve arguments environment →
      ∃ childCount returned, BiosExecution childCount child returned input.eval.world middle.eval.world firstEvents ∧
        EvlisProcedurePost input.eval middle.eval child returned values ∧ RuntimeSpareRep middle returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := evlisExists child entry invariant
    exact ⟨childCount,returned,bios,post,rep⟩
  have applyMachine : ∀ child : State,
      RuntimeApplyEntry middle child limit applyReserve function values environment →
      ∃ childCount returned, BiosExecution childCount child returned middle.eval.world current.eval.world secondEvents ∧
        ApplyProcedurePost middle.eval current.eval child returned result ∧ RuntimeSpareRep current returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := applyExists child entry middleInvariant
    exact ⟨childCount,returned,bios,post,rep⟩
  have fitWitness := fits
  obtain ⟨gcReserve,certificate,within⟩ := fitWitness
  obtain ⟨selected,value,equal⟩ := certificate
  have localBudget : 4*(selected.depth+1)≤policy.gcReserve current result := by
    rw [←equal]
    exact within
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have covered : 4+4*(selected.depth+1)≤
      AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve :=
    Nat.le_trans (Nat.add_le_add_left localBudget 4) bounds.2.2.2
  have gcTrees : ∀ tree, Represents current.eval.data.heap result tree →
      516+4*(tree.depth+1)≤(before.regs .sp).toNat ∧
      current.eval.data.next+tree.cells<8192 ∧
      limit+1+4+4*(tree.depth+1)≤(before.regs .sp).toNat := by
    intro tree represented
    have same : selected=tree := represents_unique value represented
    subst tree
    have whole := parent.room.lower
    have spare := parent.room.spare
    exact ⟨by omega,capacity selected value,by omega⟩
  obtain ⟨evlisCount,applyCount,expected,complete,fullPost,fullRep,semanticRun⟩ :=
    eval_uniform_runtime_application_bios_of_callees parent cell notQuote notCond invariant.valid
      (runtime_rep_atomic_below parent.representation.runtime) (runtime_recursive_field_bytes invariant)
      gcTrees evlisRun applyRun profile evlisMachine applyMachine
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [fullPost.stack]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two]
    have upper := parent.room.upper
    omega
  obtain ⟨actualCount,actual,after,actualEvents,bound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun now : State => (before.regs .sp).toNat<(now.regs .sp).toNat) complete crossed
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_eval_application_observed_goal_of_callees cell notQuote notCond evlisRun applyRun profile fits
      capacity evlisObserved applyObserved before parent invariant actualCount actual after actualEvents first
  rw [worldSound,eventSound] at first actualBios
  exact ⟨actualCount,actual,first,post,rep,actualCpu,actualBios⟩

/-- Pair constructive first-return existence with correctness of every actual
first return for the full ordinary application constructor. Both child pairs
use the same uniform entry/invariant as their parent targets. GC resources are
semantic fit/capacity conditions; no machine output is an extra assumption.
This composition alone does not discharge the full mutual recursion. -/
theorem runtime_eval_application_first_return_refines_of_callees {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisPair : RuntimeEvlisFirstReturnGoal input middle limit evlisReserve arguments environment values firstEvents ∧
      RuntimeEvlisObservedGoal input middle limit evlisReserve arguments environment values firstEvents)
    (applyPair : RuntimeApplyFirstReturnGoal middle current limit applyReserve function values environment result secondEvents ∧
      RuntimeApplyObservedGoal middle current limit applyReserve function values environment result secondEvents) :
    RuntimeEvalFirstReturnGoal input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) ∧
    RuntimeEvalObservedGoal input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) :=
  ⟨runtime_eval_application_first_return_goal_of_callees cell notQuote notCond evlisRun applyRun profile fits capacity
      evlisPair.1 evlisPair.2 applyPair.1 applyPair.2,
    runtime_eval_application_observed_goal_of_callees cell notQuote notCond evlisRun applyRun profile fits capacity
      evlisPair.2 applyPair.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_application_evlis_semantic_invariant
#print axioms SectorLisp.X86.runtime_eval_application_first_return_goal_of_callees
#print axioms SectorLisp.X86.runtime_eval_application_first_return_refines_of_callees
