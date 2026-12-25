import SlispCompiler.Correctness.CompilerMaterializedHeapInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Preserve the exact parsed datum under the real bottom-up materializer.
   Existing heap cells survive; fresh occurrences are not pooled.
   Aided by Muse Spark and Codex. -/
def compilerDatumValue : Datum → Value
  | .atom symbol => .atom symbol
  | .cons left right => .cons (compilerDatumValue left) (compilerDatumValue right)

theorem compiler_materialize_datum_representation (datum : Datum) (initial : BuildState) :
    ResultSatisfies ((materializeDatum datum).run initial) (fun output =>
      Extends (compilerArrayHeap initial.heap) (compilerArrayHeap output.2.heap) ∧
      Represents (compilerArrayHeap output.2.heap) output.1 (compilerDatumValue datum)) := by
  induction datum generalizing initial with
  | atom symbol =>
    change Extends (compilerArrayHeap initial.heap) (compilerArrayHeap initial.heap) ∧
      Represents (compilerArrayHeap initial.heap) (.atom symbol) (.atom symbol)
    exact ⟨extends_refl _,Represents.atom _⟩
  | cons left right ihLeft ihRight =>
    change ResultSatisfies ((materializeDatum left).run initial >>= fun first =>
      (materializeDatum right).run first.2 >>= fun second =>
      Except.ok (Ptr.cell second.2.heap.size,{second.2 with heap:=second.2.heap.push (first.1,second.1)})) _
    rw [resultSatisfies_bind,resultSatisfies_iff]
    intro first firstResult
    obtain ⟨firstFrame,firstValue⟩ := resultSatisfies_of_eq_ok (ihLeft initial) firstResult
    rw [resultSatisfies_bind,resultSatisfies_iff]
    intro second secondResult
    obtain ⟨secondFrame,secondValue⟩ := resultSatisfies_of_eq_ok (ihRight first.2) secondResult
    change Extends (compilerArrayHeap initial.heap) (compilerArrayHeap (second.2.heap.push (first.1,second.1))) ∧
      Represents (compilerArrayHeap (second.2.heap.push (first.1,second.1))) (.cell second.2.heap.size)
        (.cons (compilerDatumValue left) (compilerDatumValue right))
    rw [compilerArrayHeap_push]
    have fresh : compilerArrayHeap second.2.heap second.2.heap.size=none :=
      Array.getElem?_eq_none (Nat.le_refl _)
    have appended := write_extends fresh (first.1,second.1)
    exact ⟨extends_trans firstFrame (extends_trans secondFrame appended),
      Represents.cons (write_here _ _ _) (represents_mono appended (represents_mono secondFrame firstValue))
        (represents_mono appended secondValue)⟩

theorem compiler_materialized_datum_value {datum : Datum} {initial final : BuildState} {root : Ptr}
    (materialized : (materializeDatum datum).run initial=.ok (root,final)) :
    Represents (compilerArrayHeap final.heap) root (compilerDatumValue datum) :=
  (resultSatisfies_of_eq_ok (compiler_materialize_datum_representation datum initial) materialized).2

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_materialize_datum_representation
#print axioms SlispCompiler.Correctness.compiler_materialized_datum_value
