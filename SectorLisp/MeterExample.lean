import SectorLisp.WordExample
import SectorLisp.WordMeterBounds
import SectorLisp.MeterCoverage

namespace SectorLisp.Word.Metered
open C

def exampleTailMeter := enter (seq (enter (idle exampleState.cx))
  (seq (enter (idle exampleState.cx)) (consMeter exampleState.cx)))
def exampleArgsMeter := enter (seq (enter (idle exampleState.cx))
  (seq exampleTailMeter (consMeter exampleTail.cx)))
def exampleConsMeter := enter (consMeter exampleArguments.cx)
def exampleGcMeter := collectMeter exampleResult.cx exampleScratch.cx (frontier 7) 1 2
def exampleMeter := enter (seq exampleArgsMeter (seq exampleConsMeter exampleGcMeter))

/-- The actual word witness charges two argument cells, one CONS and one
scratch cell. The charge retains the three cells reclaimed by collection. -/
theorem example_metered :
    Run Lisp.cBuiltins exampleState (.eval (-14) 0) exampleOutput (-16) [] exampleMeter := by
  have quoteT : Run Lisp.cBuiltins exampleState (.eval (-8) 0) exampleState 4 []
      (enter (idle exampleState.cx)) :=
    .quoted (args := -6) (rest := 0) (by example_words) (by example_words)
  have quoteNil : Run Lisp.cBuiltins exampleState (.eval (-4) 0) exampleState 0 []
      (enter (idle exampleState.cx)) :=
    .quoted (args := -2) (rest := 0) (by example_words) (by example_words)
  have tail : Run Lisp.cBuiltins exampleState (.evlis (-10) 0) exampleTail (-16) []
      exampleTailMeter :=
    .argumentsCons (e := -4) (oldTail := 0) (ignored := -4) (tail := 0)
      (by example_words) quoteNil (by example_words) (.argumentsNil exampleState 0)
  have arguments : Run Lisp.cBuiltins exampleState (.evlis (-12) 0) exampleArguments (-18) []
      exampleArgsMeter :=
    .argumentsCons (e := -8) (oldTail := -10) (ignored := -8) (tail := -10)
      (by example_words) quoteT (by example_words) tail
  have applied : Run Lisp.cBuiltins exampleArguments (.apply 41 (-18) 0) exampleResult (-20) []
      exampleConsMeter :=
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
  have collected : Collect 7 exampleResult (-20) exampleOutput (-16) exampleGcMeter :=
    .run (count := 1) gc (by rfl)
  exact .application (fn := 41) (args := -12) (values := -18) (result := -20) (mark := 7)
    (by example_words) (by decide) (by decide) rfl arguments applied collected

theorem example_charge : exampleMeter.allocations = 4 := by rfl

theorem example_recorded_frontiers :
    -16384 ≤ exampleOutput.cx ∧ exampleOutput.cx ≤ 0 ∧
      ∀ cx, cx ∈ exampleMeter.counters → -16384 ≤ cx ∧ cx ≤ 0 :=
  run_frontiers_ram example_metered example_input_matches example_input_valid
    ⟨.cell 6, .atom 0, rfl, rfl, by change 6 < 7; decide, trivial⟩
    (by change 7 + 4 ≤ 8192; decide)

theorem example_erased_eval :
    Word.Eval Lisp.cBuiltins exampleState (-14) 0 exampleOutput (-16) [] :=
  run_erases example_metered

end SectorLisp.Word.Metered

#print axioms SectorLisp.Word.Metered.example_metered
#print axioms SectorLisp.Word.Metered.example_charge
#print axioms SectorLisp.Word.Metered.example_recorded_frontiers
#print axioms SectorLisp.Word.Metered.example_erased_eval
