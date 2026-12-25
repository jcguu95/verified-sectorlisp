import SlispCompiler.Correctness.CompilerInvariant
import SectorLisp.EvalHeap
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- Prove allocation chronology from the actual bottom-up materializer,
   independently of a successful machine history. Aided by Muse Spark and Codex. -/
def compilerArrayHeap (heap : Array Cell) : Heap := fun index => heap[index]?

theorem compilerArrayHeap_push (heap : Array Cell) (p q : Ptr) :
    compilerArrayHeap (heap.push (p,q)) = write (compilerArrayHeap heap) heap.size (p,q) := by
  funext index
  simp [compilerArrayHeap,Array.getElem?_push,write]

theorem compilerArrayHeap_empty : HeapInvariant (compilerArrayHeap #[]) 0 := by
  have empty : compilerArrayHeap #[] = fun _ => none := by
    funext index
    exact Array.getElem?_eq_none (by simp)
  rw [empty]
  exact empty_heapInvariant

theorem compiler_materialize_datum_heap (datum : Datum) (initial : BuildState)
    (valid : HeapInvariant (compilerArrayHeap initial.heap) initial.heap.size) :
    ResultSatisfies ((materializeDatum datum).run initial) (fun output =>
      HeapInvariant (compilerArrayHeap output.2.heap) output.2.heap.size ∧
      initial.heap.size≤output.2.heap.size ∧ OldPtr output.2.heap.size output.1) := by
  induction datum generalizing initial with
  | atom symbol =>
      change HeapInvariant (compilerArrayHeap initial.heap) initial.heap.size ∧
        initial.heap.size≤initial.heap.size ∧ OldPtr initial.heap.size (.atom symbol)
      exact ⟨valid,Nat.le_refl _,trivial⟩
  | cons p q ihp ihq =>
      change ResultSatisfies ((materializeDatum p).run initial >>= fun first =>
        (materializeDatum q).run first.2 >>= fun second =>
        Except.ok (Ptr.cell second.2.heap.size,{second.2 with heap:=second.2.heap.push (first.1,second.1)})) _
      rw [resultSatisfies_bind,resultSatisfies_iff]
      intro first firstResult
      obtain ⟨firstValid,firstOrder,firstLive⟩ := resultSatisfies_of_eq_ok (ihp initial valid) firstResult
      rw [resultSatisfies_bind,resultSatisfies_iff]
      intro second secondResult
      obtain ⟨secondValid,secondOrder,secondLive⟩ := resultSatisfies_of_eq_ok (ihq first.2 firstValid) secondResult
      change HeapInvariant (compilerArrayHeap (second.2.heap.push (first.1,second.1)))
        (second.2.heap.push (first.1,second.1)).size ∧
        initial.heap.size≤(second.2.heap.push (first.1,second.1)).size ∧
        OldPtr (second.2.heap.push (first.1,second.1)).size (.cell second.2.heap.size)
      rw [Array.size_push,compilerArrayHeap_push]
      exact ⟨heapInvariant_write secondValid (oldPtr_mono secondOrder firstLive) secondLive,
        by omega,by change second.2.heap.size<second.2.heap.size+1;omega⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compilerArrayHeap_push
#print axioms SlispCompiler.Correctness.compilerArrayHeap_empty
#print axioms SlispCompiler.Correctness.compiler_materialize_datum_heap
