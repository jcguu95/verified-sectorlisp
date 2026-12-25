import SectorLispWasm.RepairedEvalHeapInvariant
import SectorLispWasm.RepairedParsedRead
import SectorLispWasm.RepairedCopyExistence

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- A successful source invocation derives a finite result tree from its heap
postconditions; no result representation is supplied as an extra premise. -/
theorem EvalHeapResult.represents {st out : EvalState} {value : Ptr}
    (result : EvalHeapResult st out value) : ∃ tree,Represents out.data.heap value tree :=
  heapInvariant_represents result.valid result.live

/-- Outer original READ derives both the complete heap invariant and the
initialized atomic-map property needed by all evaluator fetch branches. -/
theorem parsed_evaluator_invariants (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root events) :
    HeapInvariant parsed.eval.data.heap parsed.eval.data.next ∧
    AtomicAtoms parsed.eval ∧ OldPtr parsed.eval.data.next root := by
  obtain ⟨valid,live,represented⟩:=initialized_read world source
  have atomic:=read_atomic_fields browserReaderContext source
  have initial : AtomicAtoms (InitialSource.reader world).eval := initialized_atomic_atoms world
  refine ⟨valid,?_,live⟩
  intro symbol p q found
  apply initial symbol p q
  rw [←atomic]
  exact found

/-- After actual outer READ and the browser's source reset boundary, every
finite original car-first Eval(root,NIL) preserves heap validity and the saved
initial prefix, returns a live pointer, and therefore has a finite result tree.
This is source semantics, not yet the complete machine simulation theorem. -/
theorem parsed_eval_heap (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {readEvents : List X86.BiosEvent}
    (readSource : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root readEvents)
    (replacement : Option (List X86.BiosKey)) (metadata : PrimitiveSourceMetadata)
    {out : EvalState} {result : Ptr} {events : List X86.BiosEvent}
    (evalSource : AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata)
      (ParseBoundary.source parsed.eval replacement) root (.atom 0) out result events) :
    EvalHeapResult (ParseBoundary.source parsed.eval replacement) out result ∧
      ∃ tree,Represents out.data.heap result tree := by
  obtain ⟨valid,atoms,live⟩:=parsed_evaluator_invariants world readSource
  have after:=eval_heap metadata evalSource valid atoms True.intro
  exact ⟨after,after.represents⟩

/-- Finite Eval now supplies canonical post-Eval collection certificates from
its derived heap and result tree. Only mark and copied-tree space remain scalar
source bounds; the GC result and compatibility are conclusions. This does not
insert an extra browser collection call. -/
theorem parsed_eval_gc_exists (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {readEvents : List X86.BiosEvent}
    (readSource : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root readEvents)
    (replacement : Option (List X86.BiosKey)) (metadata : PrimitiveSourceMetadata)
    {out : EvalState} {result : Ptr} {events : List X86.BiosEvent}
    (evalSource : AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata)
      (ParseBoundary.source parsed.eval replacement) root (.atom 0) out result events) :
    EvalHeapResult (ParseBoundary.source parsed.eval replacement) out result ∧
    ∃ tree,Represents out.data.heap result tree ∧
      ∀ (mark : Nat) (ceiling : EvaluationCeiling),mark≤out.data.next →
        out.data.next+tree.cells≤ceiling.heap →
        ∃ heap next copied cost,
          SourceGcCompatibility ceiling mark out result heap next copied ∧
          HeapCollectCost mark out.data.heap out.data.next result heap next copied cost ∧
          C.HeapCollect mark out.data.heap out.data.next result heap next copied ∧
          mark≤next ∧ next≤mark+tree.cells ∧ cost=1+3*(next-mark) ∧ cost≤1+3*tree.cells := by
  obtain ⟨after,tree,represented⟩:=parsed_eval_heap world readSource replacement metadata evalSource
  refine ⟨after,tree,represented,?_⟩
  intro mark ceiling order capacity
  exact CanonicalGc.source_exists represented after.valid.fresh after.valid.ordered mark order ceiling capacity

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_evaluator_invariants
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_eval_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_eval_gc_exists
