import SectorLispWasm.RepairedBindingHeapInvariant
import SectorLispWasm.RepairedCanonicalCollect
import SectorLisp.HeapCompact

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap
open Wasm SlispCompiler.Wasm

/-- Every successful branch of the original executable copier preserves
allocation history and returns a live pointer. Post-copy heap validity, child
success and root liveness are conclusions, not extra premises. -/
theorem copy_heap_invariant {src h : Heap} {mark fuel next : Nat} {p : Ptr} {r : CopyResult}
    (run : copy src mark fuel h next p=some r)
    (valid : HeapInvariant h next) (order : mark≤next) :
    HeapInvariant r.heap r.next ∧ OldPtr r.next r.root ∧ next≤r.next := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom symbol =>
      simp only [copy,Option.some.injEq] at run
      cases run
      exact ⟨valid,True.intro,Nat.le_refl _⟩
    | cell address =>
      by_cases old : address<mark
      · simp only [copy,ite_eq_left old,Option.some.injEq] at run
        cases run
        exact ⟨valid,by change address<next; omega,Nat.le_refl _⟩
      · cases found : src address with
        | none => simp [copy,old,found] at run
        | some cell =>
          rcases cell with ⟨car,cdr⟩
          cases first : copy src mark fuel h next car with
          | none => simp [copy,old,found,first] at run
          | some rp =>
            cases second : copy src mark fuel rp.heap rp.next cdr with
            | none => simp [copy,old,found,first,second] at run
            | some rq =>
              by_cases ready : rq.heap rq.next=none ∧ mark≤rq.next
              · simp only [copy,ite_eq_right old,found,first,second,ite_eq_left ready,
                  Option.some.injEq] at run
                cases run
                obtain ⟨firstValid,firstLive,firstOrder⟩:=ih first valid order
                obtain ⟨secondValid,secondLive,secondOrder⟩:=ih second firstValid (by omega)
                exact ⟨heapInvariant_write secondValid (oldPtr_mono secondOrder firstLive) secondLive,
                  by change rq.next<rq.next+1; omega,by change next≤rq.next+1; omega⟩
              · simp [copy,old,found,first,second,ready] at run

/-- The original car-first collection and real compaction preserve a complete
ordered, filled, fresh heap, live returned root and all cells below the saved
mark. Neither the output shape nor a successful machine run is assumed. -/
theorem gc_heap_invariant {src out : Heap} {mark base next : Nat} {p root : Ptr}
    (source : AssemblyLisp.CarFirstHeapCollect mark src base p out next root)
    (valid : HeapInvariant src base) (order : mark≤base) :
    HeapInvariant out next ∧ OldPtr next root ∧ OldAgree src out mark ∧ mark≤next := by
  obtain ⟨tree,r,represented,copied,heapEq,nextEq,rootEq⟩:=
    AssemblyLisp.car_first_heap_collect_result source
  obtain ⟨copyValid,copyLive,lower⟩:=copy_heap_invariant copied valid order
  obtain ⟨_,closed,allowed⟩:=C.copy_region_invariant copied
    (C.regionClosed_initial (heapOrdered_oldClosed valid.ordered mark)) order (Nat.le_refl _)
  have countEq : base+(r.next-base)=r.next := by omega
  have countedValid : HeapInvariant r.heap (base+(r.next-base)) := by
    rw [countEq]; exact copyValid
  have countedClosed : C.RegionClosed r.heap mark base (base+(r.next-base)) := by
    rw [countEq]; exact closed
  have countedRoot : C.Allowed mark base (base+(r.next-base)) r.root := by
    rw [countEq]; exact allowed
  rw [heapEq,nextEq,rootEq]
  refine ⟨C.compactHeap_invariant order countedValid countedClosed,
    C.compactHeap_root_live countedRoot,?_,by omega⟩
  intro address before
  rw [C.compactHeap_old _ _ _ _ _ before]
  exact (collect_frame (copy_collect copied)).2 address before

/-- Actual current native16 execution now derives its post-collection source
heap invariant, live root and preservation of cells below the saved mark.
The initial invariant is supplied by READ or a preceding evaluator step;
physical representation and scalar resources remain the existing duties. -/
theorem current_gc_with_heap (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (maxToken : Nat) (fits : maxToken<32768)
    {st : AssemblyLisp.EvalState} {fuel finish mark : Nat} {p : Ptr} {v : Value}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) st [] (1+3*v.cells) ceiling
      fuel finish steps pending hits s caller m w dynamic)
    (valid : HeapInvariant st.data.heap st.data.next) (order : mark≤st.data.next)
    (encoded : Encodable p) (represented : Represents st.data.heap p v)
    (capacity : st.data.next+v.cells≤ceiling.heap) (b : HostBindings) :
    ∃ out next root cost actions s' m' w',
      SourceGcCompatibility ceiling mark st p out next root ∧
      C.HeapCollect mark st.data.heap st.data.next p out next root ∧ Represents out root v ∧
      HeapInvariant out next ∧ OldPtr next root ∧ OldAgree st.data.heap out mark ∧ mark≤next ∧
      cost=1+3*(next-mark) ∧ cost≤1+3*v.cells ∧
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      EvaluationState (Profiles.evaluator options).toEvaluatorRuntime
        (InitializedEvaluator.bounds options maxToken fits) (AssemblyLisp.collect st out next)
        (fuel-cost) finish (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧
      Encodable root ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  obtain ⟨out,next,root,cost,actions,s',m',w',compatible,original,value,ticks,budget,
    run,state,rootValid,growth,effects,input⟩:=CanonicalGc.current options maxToken fits
      inputs valid.ordered order encoded represented capacity b
  obtain ⟨after,live,oldAgree,lower⟩:=gc_heap_invariant compatible.collected valid order
  exact ⟨out,next,root,cost,actions,s',m',w',compatible,original,value,after,live,oldAgree,lower,
    ticks,budget,run,state,rootValid,growth,effects,input⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.copy_heap_invariant
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.gc_heap_invariant
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.current_gc_with_heap
