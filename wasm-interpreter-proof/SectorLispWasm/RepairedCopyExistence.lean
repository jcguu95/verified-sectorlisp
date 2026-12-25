import SectorLispWasm.RepairedCollectorSimulation
import SectorLispWasm.CertifiedSourceCost

namespace SectorLisp.WasmBridge.RepairedReader.CanonicalGc
open Wasm SlispCompiler.Wasm

/-- Pure fresh destination region for the original executable logical copier. -/
def Fresh (heap : Heap) (next : Nat) : Prop := ∀ index,next≤index → heap index=none

/-- Every finite represented tree admits the original car-first copy when its
destination is fresh and depth fuel suffices. Sharing is expanded exactly as in
the original copier. No machine execution or successful copy result is assumed. -/
theorem copy_exists {src : Heap} {p : Ptr} {v : Value}
    (represented : Represents src p v) (mark : Nat) (heap : Heap) (next fuel : Nat)
    (fresh : Fresh heap next) (order : mark≤next) (depth : v.depth<fuel) :
    ∃ r : CopyResult, copy src mark fuel heap next p=some r ∧
      Fresh r.heap r.next ∧ next≤r.next ∧ r.next≤next+v.cells := by
  induction represented generalizing heap next fuel with
  | atom symbol =>
    cases fuel with
    | zero => simp [Value.depth] at depth
    | succ fuel => exact ⟨⟨heap,next,.atom symbol⟩,rfl,fresh,Nat.le_refl _,by simp [Value.cells]⟩
  | @cons index p q x y found hp hq ihp ihq =>
    cases fuel with
    | zero => simp [Value.depth] at depth
    | succ fuel =>
      by_cases old : index<mark
      · refine ⟨⟨heap,next,.cell index⟩,?_,fresh,Nat.le_refl _,by change next≤next+(Value.cons x y).cells; omega⟩
        simp [copy,old]
      · have dx : x.depth<fuel := by
          have h:=Nat.le_max_left x.depth y.depth
          simp only [Value.depth] at depth; omega
        have dy : y.depth<fuel := by
          have h:=Nat.le_max_right x.depth y.depth
          simp only [Value.depth] at depth; omega
        obtain ⟨rp,copyP,freshP,lowerP,upperP⟩:=ihp heap next fuel fresh order dx
        obtain ⟨rq,copyQ,freshQ,lowerQ,upperQ⟩:=ihq rp.heap rp.next fuel freshP (by omega) dy
        have vacant : rq.heap rq.next=none := freshQ _ (Nat.le_refl _)
        have marker : mark≤rq.next := by omega
        have ready : rq.heap rq.next=none ∧ mark≤rq.next := ⟨vacant,marker⟩
        refine ⟨⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩,?_,?_,by dsimp; omega,?_⟩
        · simp only [copy,ite_eq_right old,found,copyP,copyQ,ite_eq_left ready]
        · intro index after
          change rq.next+1≤index at after
          change write rq.heap rq.next (rp.root,rq.root) index=none
          unfold write
          rw [ite_eq_right (by omega)]
          exact freshQ _ (by omega)
        · change rq.next+1≤next+(Value.cons x y).cells
          simp only [Value.cells]; omega

/-- Pure source existence for canonical collection, exact identities and exact
tick annotation. Original mixed GC remains available through erasure; no claim
equates its other allocation orders with these car-first identities. -/
theorem source_exists {st : AssemblyLisp.EvalState} {p : Ptr} {v : Value}
    (represented : Represents st.data.heap p v) (fresh : Fresh st.data.heap st.data.next)
    (ordered : HeapOrdered st.data.heap) (mark : Nat) (order : mark≤st.data.next)
    (ceiling : EvaluationCeiling) (space : st.data.next+v.cells≤ceiling.heap) :
    ∃ out next root cost,
      SourceGcCompatibility ceiling mark st p out next root ∧
      HeapCollectCost mark st.data.heap st.data.next p out next root cost ∧
      C.HeapCollect mark st.data.heap st.data.next p out next root ∧
      mark≤next ∧ next≤mark+v.cells ∧ cost=1+3*(next-mark) ∧ cost≤1+3*v.cells := by
  obtain ⟨r,copied,fresh',lower,upper⟩:=copy_exists represented mark st.data.heap st.data.next
    (v.depth+1) fresh order (by omega)
  have collected : AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next p
      (C.compactHeap r.heap mark st.data.next (r.next-st.data.next))
      (mark+(r.next-st.data.next)) (mapPtr (C.renumber mark st.data.next) r.root) :=
    .run represented copied
  have original:=AssemblyLisp.car_first_heap_collect_erases collected
  obtain ⟨cost,costed⟩:=heap_collect_cost_exists original
  have ticks:=heap_collect_cost_ticks costed
  refine ⟨_,_,_,cost,⟨collected,ordered,order,v,represented,by omega⟩,costed,original,ticks.1,?_,ticks.2,?_⟩
  · omega
  · omega

end SectorLisp.WasmBridge.RepairedReader.CanonicalGc
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.copy_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.source_exists
