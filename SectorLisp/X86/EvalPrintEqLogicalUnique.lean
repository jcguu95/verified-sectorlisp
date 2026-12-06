import SectorLisp.X86.EvalPrintEqLogicalMismatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- No alternate logical derivation of the quoted fixture can change its
state, EQ value or empty event sequence under the fixed concrete tag profile. -/
theorem eval_print_eq_quoted_unique {output : Lisp.State} {result : Ptr} {events : List Lisp.IoEvent}
    (run : Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data
      (.cell 1) (.atom 0) output result events) :
    output=evalPrintEqFixtureSemantic.data ∧ result=.atom 47 ∧ events=[] := by
  cases run with
  | quoted first second =>
    change some (Ptr.atom 12,Ptr.cell 0)=some (_,_) at first
    rcases Prod.mk.inj (Option.some.inj first) with ⟨rfl,rfl⟩
    change some (Ptr.atom 47,Ptr.atom 0)=some (_,_) at second
    rcases Prod.mk.inj (Option.some.inj second) with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | conditional first _ _ =>
    simp [evalPrintEqFixtureBuiltins,Lisp.fetch,evalPrintEqFixtureSemantic,evalPrintEqFixtureHeap] at first
  | application first notQuote _ _ _ _ =>
    change some (Ptr.atom 12,Ptr.cell 0)=some (_,_) at first
    rcases Prod.mk.inj (Option.some.inj first) with ⟨rfl,rfl⟩
    exact False.elim (notQuote rfl)

theorem eval_print_eq_evlis_unique {output : Lisp.State} {result : Ptr} {events : List Lisp.IoEvent}
    (run : Lisp.Evlis evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data
      (.cell 2) (.atom 0) output result events) :
    output=evalPrintEqLogicalAllocated ∧ result=.cell 4 ∧ events=[] := by
  cases run with
  | cons first evaluated second tail =>
    change some (Ptr.cell 1,Ptr.atom 0)=some (_,_) at first
    rcases Prod.mk.inj (Option.some.inj first) with ⟨rfl,rfl⟩
    rcases eval_print_eq_quoted_unique evaluated with ⟨rfl,rfl,rfl⟩
    change some (Ptr.cell 1,Ptr.atom 0)=some (_,_) at second
    rcases Prod.mk.inj (Option.some.inj second) with ⟨rfl,rfl⟩
    cases tail <;> simp_all [Lisp.fetch,evalPrintEqLogicalAllocated,Lisp.alloc,evalPrintEqFixtureSemantic]

/-- The concrete distinct builtin tags eliminate every other Apply rule;
the anonymous atom fetch and resolve threshold also exclude those cases. -/
theorem eval_print_eq_apply_only_nil {output : Lisp.State} {result : Ptr} {events : List Lisp.IoEvent}
    (run : Lisp.Apply evalPrintEqFixtureBuiltins evalPrintEqLogicalAllocated
      (.atom 28) (.cell 4) (.atom 0) output result events) : result=.atom 0 := by
  cases run <;> simp_all [evalPrintEqFixtureBuiltins,Lisp.fetch]

/-- An atomic NIL root can only use LogicalGc.atom, and mapPtr retains it. -/
theorem logical_collection_nil_only {mark base next : Nat} {heap output : Heap} {result : Ptr}
    (run : C.HeapCollect mark heap base (.atom 0) output next result) : result=.atom 0 := by
  cases run with
  | run copied =>
    cases copied
    rfl

/-- Every logical Eval derivation of the full initialized PRINT/QUOTE tree
has NIL result, including every allowed evaluation/collection constructor.
This strengthens a mere existence of one logical NIL derivation. -/
theorem eval_print_eq_logical_result_unique {output : Lisp.State} {result : Ptr} {events : List Lisp.IoEvent}
    (run : Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data
      (.cell 3) (.atom 0) output result events) : result=.atom 0 := by
  cases run with
  | quoted first _ =>
    simp [evalPrintEqFixtureBuiltins,Lisp.fetch,evalPrintEqFixtureSemantic,evalPrintEqFixtureHeap] at first
  | conditional first _ _ =>
    simp [evalPrintEqFixtureBuiltins,Lisp.fetch,evalPrintEqFixtureSemantic,evalPrintEqFixtureHeap] at first
  | application first _ _ sequenced applied collected =>
    change some (Ptr.atom 28,Ptr.cell 2)=some (_,_) at first
    rcases Prod.mk.inj (Option.some.inj first) with ⟨rfl,rfl⟩
    rcases eval_print_eq_evlis_unique sequenced with ⟨rfl,rfl,rfl⟩
    have nilResult := eval_print_eq_apply_only_nil applied
    rw [nilResult] at collected
    exact logical_collection_nil_only collected

/-- No logical Eval result under the retained fixed-tag rules can match the
actual result of this represented, initialized Eval-entry fixture. The
actual112 trace is supplied by prior proofs. This remains model-level:
boot/reader reachability and physical BIOS compatibility are separate. -/
theorem eval_print_eq_no_matching_logical_result :
    ¬ (∃ output result events,
      Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data (.cell 3) (.atom 0)
        output result events ∧ evalPrintEqFixtureOut.regs .ax=encodePtr result) := by
  intro witness
  rcases witness with ⟨output,result,events,logical,word⟩
  have nilResult := eval_print_eq_logical_result_unique logical
  rw [nilResult] at word
  exact eval_print_eq_direct_non_nil word

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_print_eq_quoted_unique
#print axioms SectorLisp.X86.eval_print_eq_evlis_unique
#print axioms SectorLisp.X86.eval_print_eq_apply_only_nil
#print axioms SectorLisp.X86.logical_collection_nil_only
#print axioms SectorLisp.X86.eval_print_eq_logical_result_unique
#print axioms SectorLisp.X86.eval_print_eq_no_matching_logical_result
