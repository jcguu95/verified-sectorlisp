import SectorLisp.WordRefinement

namespace SectorLisp.Word
open C

/-- The seven cons cells of (CONS (QUOTE T) (QUOTE NIL)). -/
def exampleHeap0 : Lisp.State := ⟨fun _ => none, 0⟩
def exampleHeap1 := Lisp.alloc exampleHeap0 (.atom 0) (.atom 0)
def exampleHeap2 := Lisp.alloc exampleHeap1 (.atom 6) (.cell 0)
def exampleHeap3 := Lisp.alloc exampleHeap2 (.atom 4) (.atom 0)
def exampleHeap4 := Lisp.alloc exampleHeap3 (.atom 6) (.cell 2)
def exampleHeap5 := Lisp.alloc exampleHeap4 (.cell 1) (.atom 0)
def exampleHeap6 := Lisp.alloc exampleHeap5 (.cell 3) (.cell 4)
def exampleHeap := Lisp.alloc exampleHeap6 (.atom 41) (.cell 5)

def exampleState0 : State := ⟨fun _ => 0, 0⟩
def exampleState1 := alloc exampleState0 0 0
def exampleState2 := alloc exampleState1 6 (-2)
def exampleState3 := alloc exampleState2 4 0
def exampleState4 := alloc exampleState3 6 (-6)
def exampleState5 := alloc exampleState4 (-4) 0
def exampleState6 := alloc exampleState5 (-8) (-10)
def exampleState := alloc exampleState6 41 (-12)

def exampleTail := alloc exampleState 0 0
def exampleArguments := alloc exampleTail 4 (-16)
def exampleResult := alloc exampleArguments 4 0
def exampleScratch := wordCons exampleResult.memory exampleResult.cx 4 0
  (frontier 7 - exampleResult.cx)
def exampleOutput : State :=
  ⟨(move 2 exampleScratch.memory (frontier 7) exampleResult.cx).memory, -16⟩

theorem example_input_valid : Lisp.Valid exampleHeap := by
  have v0 : Lisp.Valid exampleHeap0 := empty_heapInvariant
  have v1 : Lisp.Valid exampleHeap1 := Lisp.alloc_valid v0 trivial trivial
  have v2 : Lisp.Valid exampleHeap2 := Lisp.alloc_valid v1 trivial (by change 0 < 1; decide)
  have v3 : Lisp.Valid exampleHeap3 := Lisp.alloc_valid v2 trivial trivial
  have v4 : Lisp.Valid exampleHeap4 := Lisp.alloc_valid v3 trivial (by change 2 < 3; decide)
  have v5 : Lisp.Valid exampleHeap5 := Lisp.alloc_valid v4 (by change 1 < 4; decide) trivial
  have v6 : Lisp.Valid exampleHeap6 := Lisp.alloc_valid v5 (by change 3 < 5; decide) (by change 4 < 5; decide)
  exact Lisp.alloc_valid v6 trivial (by change 5 < 6; decide)

theorem example_input_matches : Matches exampleState exampleHeap := by
  have m0 : Matches exampleState0 exampleHeap0 := ⟨rfl, by intro a p q found; cases found⟩
  have m1 : Matches exampleState1 exampleHeap1 := (alloc_matches m0 (.atom 0) (.atom 0)).1
  have m2 : Matches exampleState2 exampleHeap2 := (alloc_matches m1 (.atom 6) (.cell 0)).1
  have m3 : Matches exampleState3 exampleHeap3 := (alloc_matches m2 (.atom 4) (.atom 0)).1
  have m4 : Matches exampleState4 exampleHeap4 := (alloc_matches m3 (.atom 6) (.cell 2)).1
  have m5 : Matches exampleState5 exampleHeap5 := (alloc_matches m4 (.cell 1) (.atom 0)).1
  have m6 : Matches exampleState6 exampleHeap6 := (alloc_matches m5 (.cell 3) (.cell 4)).1
  exact (alloc_matches m6 (.atom 41) (.cell 5)).1

macro "example_words" : tactic => `(tactic| (
  simp [Fields, exampleOutput, exampleScratch, exampleResult, exampleArguments, exampleTail,
    exampleState, exampleState6, exampleState5, exampleState4, exampleState3,
    exampleState2, exampleState1, exampleState0, alloc, wordCons, store, frontier, move, Lisp.cBuiltins]
))

theorem example_eval_runs : Eval Lisp.cBuiltins exampleState (-14) 0 exampleOutput (-16) [] := by
  have quoteT : Eval Lisp.cBuiltins exampleState (-8) 0 exampleState 4 [] :=
    .quoted (args := -6) (rest := 0) (by example_words) (by example_words)
  have quoteNil : Eval Lisp.cBuiltins exampleState (-4) 0 exampleState 0 [] :=
    .quoted (args := -2) (rest := 0) (by example_words) (by example_words)
  have tail : Evlis Lisp.cBuiltins exampleState (-10) 0 exampleTail (-16) [] :=
    .cons (e := -4) (oldTail := 0) (ignored := -4) (tail := 0)
      (by example_words) quoteNil (by example_words) (.nil exampleState 0)
  have arguments : Evlis Lisp.cBuiltins exampleState (-12) 0 exampleArguments (-18) [] :=
    .cons (e := -8) (oldTail := -10) (ignored := -8) (tail := -10)
      (by example_words) quoteT (by example_words) tail
  have applied : Apply Lisp.cBuiltins exampleArguments 41 (-18) 0 exampleResult (-20) [] :=
    .cons (p := 4) (tail := -16) (q := 0) (rest := 0) (by example_words) (by example_words)
  have gc : GcRun 7 (frontier 7 - exampleResult.cx) exampleResult.memory exampleResult.cx (-20)
      exampleScratch [.read (-20) 4, .read (-19) 0, .write (-21) 0, .write (-22) 4] 2 := by
    have car : exampleResult.memory (-20) = 4 := by example_words
    have cdr : exampleResult.memory (-19) = 0 := by example_words
    have cp : GcRun 7 (frontier 7 - exampleResult.cx) exampleResult.memory exampleResult.cx
        (exampleResult.memory (-20)) ⟨exampleResult.memory, exampleResult.cx, 4⟩ [] 1 := by
      rw [car]
      exact .done _ _ _ (by change (-14 : Int) ≤ 4; decide)
    have cq : GcRun 7 (frontier 7 - exampleResult.cx) exampleResult.memory exampleResult.cx
        (exampleResult.memory (-20 + 1)) ⟨exampleResult.memory, exampleResult.cx, 0⟩ [] 1 := by
      change GcRun 7 (frontier 7 - exampleResult.cx) exampleResult.memory exampleResult.cx
        (exampleResult.memory (-19)) _ [] 1
      rw [cdr]
      exact .done _ _ _ (by change (-14 : Int) ≤ 0; decide)
    have copied := GcRun.carFirst (x := -20) (by change (-20 : Int) < -14; decide) cp cq
    simpa [exampleScratch, consAccess, car, cdr, exampleResult, exampleArguments, exampleTail,
      exampleState, exampleState6, exampleState5, exampleState4, exampleState3,
      exampleState2, exampleState1, exampleState0, alloc, wordCons, store] using copied
  have collected : Collect 7 exampleResult (-20) exampleOutput (-16) :=
    .run (count := 1) gc (by rfl)
  exact .application (fn := 41) (args := -12) (values := -18) (result := -20) (mark := 7)
    (by example_words) (by decide) (by decide) rfl arguments applied collected

/-- The concrete witness yields a Lisp derivation, complete output layout,
stable caller identities and a finite tree in the moved word memory. -/
theorem example_lisp_correspondence :
    ∃ h' p v, Lisp.Eval Lisp.cBuiltins exampleHeap (.cell 6) (.atom 0) h' p [] ∧
      Matches exampleOutput h' ∧ (-16 : Int) = encodePtr p ∧ Lisp.Valid h' ∧
      Lisp.Keeps exampleHeap h' ∧ OldPtr h'.next p ∧ Represents h'.heap p v ∧
      CRepresents exampleOutput.memory (-16) v :=
  eval_correspondence example_eval_runs example_input_matches example_input_valid rfl rfl
    (by change 6 < 7; decide) trivial

theorem example_output_tree :
    CRepresents exampleOutput.memory (-16) (.cons (.atom 4) (.atom 0)) := by
  have car : exampleOutput.memory (-16) = 4 := by example_words
  have cdr : exampleOutput.memory (-15) = 0 := by example_words
  apply CRepresents.cons (by decide)
  · rw [car]; exact .atom 4
  · change CRepresents exampleOutput.memory (exampleOutput.memory (-15)) (.atom 0)
    rw [cdr]; exact .atom 0

theorem example_exact_result :
    ∃ h', Lisp.Eval Lisp.cBuiltins exampleHeap (.cell 6) (.atom 0) h' (.cell 7) [] ∧
      h'.next = 8 ∧ Matches exampleOutput h' ∧ Lisp.Valid h' ∧ Lisp.Keeps exampleHeap h' ∧
      Represents h'.heap (.cell 7) (.cons (.atom 4) (.atom 0)) := by
  obtain ⟨h', p, v, evaluated, matched, rootEq, valid, kept, live, tree, words⟩ :=
    example_lisp_correspondence
  have pointer : p = .cell 7 := encodePtr_injective rootEq.symm
  subst p
  have next : h'.next = 8 := by
    have counter := matched.1
    change (-16 : Int) = frontier h'.next at counter
    unfold frontier at counter
    omega
  have desired : Represents h'.heap (.cell 7) (.cons (.atom 4) (.atom 0)) :=
    tree_decode matched valid live example_output_tree
  exact ⟨h', evaluated, next, matched, valid, kept, desired⟩

end SectorLisp.Word

#print axioms SectorLisp.Word.example_eval_runs
#print axioms SectorLisp.Word.example_lisp_correspondence
#print axioms SectorLisp.Word.example_exact_result
