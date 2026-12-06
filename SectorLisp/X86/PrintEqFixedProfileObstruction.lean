import SectorLisp.X86.PrintEqFixtureDirect

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- Concrete distinct assembly tag profile used to compare the retained
logical rules to the actual PRINT primitive. No logical rule is changed. -/
def printEqFixedProfile : Lisp.Builtins := ⟨4,12,18,23,28,50,34,38,42,47,50⟩

/-- Every logical Apply derivation for the concrete PRINT/EQ argument
fixture returns NIL. Distinct tags exclude other builtins; atomic function
fetch and resolve threshold exclude the remaining rules. -/
theorem print_eq_fixed_profile_result_unique {output : Lisp.State} {result : Ptr} {events : List Lisp.IoEvent}
    (run : Lisp.Apply printEqFixedProfile printEqFixtureSemantic.data (.atom 28) (.cell 0) (.atom 0)
      output result events) : result=.atom 0 := by
  cases run <;> simp_all [printEqFixedProfile,Lisp.fetch]

/-- No alternative logical Apply derivation can match the actual encoded
result of the sealed43-step identity-handler fixture. This is a local model
counterexample, not full Eval/boot/reader or physical BIOS correctness. -/
theorem print_eq_fixed_profile_no_matching_result :
    ¬ (∃ output result events,
      Lisp.Apply printEqFixedProfile printEqFixtureSemantic.data (.atom 28) (.cell 0) (.atom 0)
        output result events ∧ printEqDirectOut.regs .ax=encodePtr result) := by
  intro witness
  rcases witness with ⟨output,result,events,logical,word⟩
  have nilResult := print_eq_fixed_profile_result_unique logical
  rw [nilResult] at word
  exact print_eq_direct_non_nil word

/-- An actual architecture execution and represented initial argument heap
exist, while no logical Apply result matches that execution's return word.
The identity-service world witnesses are already in the sealed dependency. -/
theorem print_eq_fixed_profile_counterexample :
    EvalMemoryRep printEqFixtureSemantic printEqFixtureState ∧
    ArchitectureCore.Steps 43 printEqFixtureState printEqDirectOut ∧
    ¬ (∃ output result events,
      Lisp.Apply printEqFixedProfile printEqFixtureSemantic.data (.atom 28) (.cell 0) (.atom 0)
        output result events ∧ printEqDirectOut.regs .ax=encodePtr result) :=
  ⟨print_eq_fixture_memory_rep,print_eq_direct_execution,print_eq_fixed_profile_no_matching_result⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_eq_fixed_profile_result_unique
#print axioms SectorLisp.X86.print_eq_fixed_profile_no_matching_result
#print axioms SectorLisp.X86.print_eq_fixed_profile_counterexample
