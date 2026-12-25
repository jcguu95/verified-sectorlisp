import SectorLisp.AssemblyConcreteStackBudget

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The car-first collection's represented finite value supplies its exact
recursive stack allowance. This contains no machine state or desired return. -/
def GcStackCertificate (st : RuntimeEvalState) (root : Ptr) (reserve : Nat) : Prop :=
  ∃ value : Value, Represents st.eval.data.heap root value ∧ reserve=4*(value.depth+1)

theorem gc_profile_has_stack {initialNext : Nat} {st : RuntimeEvalState}
    {root outputRoot : Ptr} {outputHeap : Heap} {outputNext : Nat}
    (profile : AssemblyLisp.CarFirstHeapCollect initialNext st.eval.data.heap st.eval.data.next
      root outputHeap outputNext outputRoot) : ∃ reserve, GcStackCertificate st root reserve := by
  obtain ⟨value,copied,represented,execution,heapResult,nextResult,rootResult⟩ :=
    AssemblyLisp.car_first_heap_collect_result profile
  exact ⟨4*(value.depth+1),⟨value,represented,rfl⟩⟩

theorem gc_stack_certificate_lower {st : RuntimeEvalState} {root : Ptr} {reserve : Nat}
    (certificate : GcStackCertificate st root reserve) : 4≤reserve := by
  obtain ⟨value,represented,budget⟩ := certificate
  rw [budget]
  omega

/-- The represented value fixes the allowance; a second semantic witness
cannot choose a different depth for the same heap and root. -/
theorem gc_stack_certificate_unique {st : RuntimeEvalState} {root : Ptr} {first second : Nat}
    (firstCertificate : GcStackCertificate st root first)
    (secondCertificate : GcStackCertificate st root second) : first=second := by
  obtain ⟨firstValue,firstRep,firstBudget⟩ := firstCertificate
  obtain ⟨secondValue,secondRep,secondBudget⟩ := secondCertificate
  have same : firstValue=secondValue := represents_unique firstRep secondRep
  rw [firstBudget,secondBudget,same]

def GcStackFits (policy : StackPolicy) (st : RuntimeEvalState) (root : Ptr) : Prop :=
  ∃ reserve, GcStackCertificate st root reserve ∧ reserve≤policy.gcReserve st root

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.gc_profile_has_stack
#print axioms SectorLisp.AssemblyConcrete.gc_stack_certificate_lower
#print axioms SectorLisp.AssemblyConcrete.gc_stack_certificate_unique
