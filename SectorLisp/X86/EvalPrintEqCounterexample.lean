import SectorLisp.X86.EvalPrintEqLogicalUnique

namespace SectorLisp.X86

/-- A represented, code-loaded initialized Eval input has an actual112-step
execution whose return word matches no logical result under the retained
fixed-tag Lisp rules. The BIOS environment is the explicit identity-handler
fixture; no boot/reader reachability or physical BIOS claim is made. -/
theorem eval_print_eq_counterexample :
    CodeLoaded evalPrintEqFixtureState ∧
    EvalMemoryRep evalPrintEqFixtureSemantic evalPrintEqFixtureState ∧
    Represents evalPrintEqFixtureHeap (.cell 3) evalPrintEqFixtureValue ∧
    ArchitectureCore.Steps 112 evalPrintEqFixtureState evalPrintEqFixtureOut ∧
    ¬ (∃ output result events,
      Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data (.cell 3) (.atom 0)
        output result events ∧ evalPrintEqFixtureOut.regs .ax=encodePtr result) :=
  ⟨eval_print_eq_fixture_image,eval_print_eq_fixture_memory_rep,eval_print_eq_fixture_value,
    eval_print_eq_direct_execution,eval_print_eq_no_matching_logical_result⟩

/-- Even at this single initialized input, a universal machine-to-logical
result matching claim is false. This excludes a stronger all-input theorem
that includes this fixture and this identity-handler execution. -/
theorem eval_print_eq_no_uniform_result_matching :
    ¬ (∀ out : State, ArchitectureCore.Steps 112 evalPrintEqFixtureState out →
      ∃ output result events,
        Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data (.cell 3) (.atom 0)
          output result events ∧ out.regs .ax=encodePtr result) := by
  intro matching
  exact eval_print_eq_no_matching_logical_result
    (matching evalPrintEqFixtureOut eval_print_eq_direct_execution)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_print_eq_counterexample
#print axioms SectorLisp.X86.eval_print_eq_no_uniform_result_matching
