import SectorLisp.X86.EvalPrintEqFixtureDirect

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- Concrete assembly tag profile for this quoted PRINT fixture. Existing
Lisp.Eval/Apply rules, including PRINT's NIL result, are retained verbatim.
This does not claim all C and assembly profiles have equivalent behavior. -/
def evalPrintEqFixtureBuiltins : Lisp.Builtins := ⟨4,12,18,23,28,50,34,38,42,47,50⟩

def evalPrintEqLogicalAllocated :=
  Lisp.alloc evalPrintEqFixtureSemantic.data (.atom 47) (.atom 0)

/-- Logical return collection of an atom drops the one temporary Evlis cell
and retains the four original ordered cells. This uses the existing compact
heap operation, not an assumed collection result. -/
theorem eval_print_eq_logical_compact :
    C.compactHeap evalPrintEqLogicalAllocated.heap 4 5 0=evalPrintEqFixtureHeap := by
  funext address
  by_cases old : address < 4
  · simp only [C.compactHeap,if_pos old]
    change write evalPrintEqFixtureHeap 4 (.atom 47,.atom 0) address=evalPrintEqFixtureHeap address
    simp only [write,if_neg (Nat.ne_of_lt old)]
  · have empty : evalPrintEqFixtureHeap address=none := by
      cases found : evalPrintEqFixtureHeap address with
      | none => rfl
      | some pair =>
        rcases pair with ⟨car,cdr⟩
        have bound := eval_print_eq_fixture_heap_bound found
        omega
    simp only [C.compactHeap,Nat.add_zero,if_neg old]
    exact empty.symm

theorem eval_print_eq_logical_collection :
    C.HeapCollect 4 evalPrintEqLogicalAllocated.heap 5 (.atom 0)
      evalPrintEqFixtureHeap 4 (.atom 0) := by
  have raw := C.HeapCollect.run (mark := 4) (h := evalPrintEqLogicalAllocated.heap) (base := 5)
    (LogicalGc.atom (src := evalPrintEqLogicalAllocated.heap) (mark := 4) evalPrintEqLogicalAllocated.heap 5 0)
  change C.HeapCollect 4 evalPrintEqLogicalAllocated.heap 5 (.atom 0)
    (C.compactHeap evalPrintEqLogicalAllocated.heap 4 5 0) 4 (.atom 0) at raw
  rw [eval_print_eq_logical_compact] at raw
  exact raw

/-- Full retained logical Eval derivation for the same initialized expression:
QUOTE returns EQ, Evlis allocates its argument cell, PRINT returns NIL, and
logical collection restores the original four-cell heap/frontier. -/
theorem eval_print_eq_logical_nil (cfg : Lisp.Builtins)
    (quoteTag : cfg.quoteTag=12) (printTag : cfg.printTag=28) (condTag : cfg.condTag=18) :
    Lisp.Eval cfg evalPrintEqFixtureSemantic.data (.cell 3) (.atom 0)
      evalPrintEqFixtureSemantic.data (.atom 0) [.printObject (.atom 47)] := by
  have quoted : Lisp.Eval cfg evalPrintEqFixtureSemantic.data (.cell 1) (.atom 0)
      evalPrintEqFixtureSemantic.data (.atom 47) [] := by
    apply Lisp.Eval.quoted (args := .cell 0) (rest := .atom 0)
    · change Lisp.fetch evalPrintEqFixtureHeap (.cell 1)=some (.atom cfg.quoteTag,.cell 0)
      rw [quoteTag]
      rfl
    · rfl
  have sequenced : Lisp.Evlis cfg evalPrintEqFixtureSemantic.data (.cell 2) (.atom 0)
      evalPrintEqLogicalAllocated (.cell 4) [] :=
    Lisp.Evlis.cons (st1 := evalPrintEqFixtureSemantic.data) (st2 := evalPrintEqFixtureSemantic.data)
      (e := .cell 1) (oldTail := .atom 0) (value := .atom 47) (ignored := .cell 1)
      (tail := .atom 0) (values := .atom 0) rfl quoted rfl
      (Lisp.Evlis.nil evalPrintEqFixtureSemantic.data (.atom 0))
  have printed : Lisp.Apply cfg evalPrintEqLogicalAllocated (.atom 28) (.cell 4) (.atom 0)
      evalPrintEqLogicalAllocated (.atom 0) [.printObject (.atom 47)] := by
    have logical := Lisp.Apply.printObject (cfg := cfg) (st := evalPrintEqLogicalAllocated)
      (args := .cell 4) (env := .atom 0) (p := .atom 47) (rest := .atom 0) (value := .atom 47)
      rfl (Represents.atom 47)
    simpa only [printTag] using logical
  exact Lisp.Eval.application (fn := .atom 28) (args := .cell 2)
    (values := .cell 4) (result := .atom 0) rfl
    (by simp only [quoteTag]; decide) (by simp only [condTag]; decide)
    sequenced printed eval_print_eq_logical_collection

theorem eval_print_eq_logical_fixture_nil :
    Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data (.cell 3) (.atom 0)
      evalPrintEqFixtureSemantic.data (.atom 0) [.printObject (.atom 47)] :=
  eval_print_eq_logical_nil evalPrintEqFixtureBuiltins rfl rfl rfl

/-- Inhabited full Eval-entry model mismatch: exact initialized tree/heap,
actual112 machine steps, and a retained logical Eval-NIL derivation are all
supplied by prior proofs. No expected machine result or callee postcondition
is a premise. Boot/reader reachability and physical BIOS remain unproved. -/
theorem eval_print_eq_logical_machine_mismatch :
    ∃ out : State, EvalMemoryRep evalPrintEqFixtureSemantic evalPrintEqFixtureState ∧
      Represents evalPrintEqFixtureHeap (.cell 3) evalPrintEqFixtureValue ∧
      ArchitectureCore.Steps 112 evalPrintEqFixtureState out ∧
      Lisp.Eval evalPrintEqFixtureBuiltins evalPrintEqFixtureSemantic.data (.cell 3) (.atom 0)
        evalPrintEqFixtureSemantic.data (.atom 0) [.printObject (.atom 47)] ∧
      out.regs .ax ≠ encodePtr (.atom 0) :=
  ⟨evalPrintEqFixtureOut,eval_print_eq_fixture_memory_rep,eval_print_eq_fixture_value,
    eval_print_eq_direct_execution,eval_print_eq_logical_fixture_nil,eval_print_eq_direct_non_nil⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_print_eq_logical_compact
#print axioms SectorLisp.X86.eval_print_eq_logical_collection
#print axioms SectorLisp.X86.eval_print_eq_logical_nil
#print axioms SectorLisp.X86.eval_print_eq_logical_fixture_nil
#print axioms SectorLisp.X86.eval_print_eq_logical_machine_mismatch
