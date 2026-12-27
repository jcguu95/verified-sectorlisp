import SectorLispWasm.RepairedRawCollectorSourceExecution

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

private theorem logical_frontier {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) : next≤result.next := by
  obtain ⟨cost,costed⟩:=logical_gc_cost_exists source
  obtain ⟨copied,frontier,ticks⟩:=logical_gc_cost_allocation_count costed
  omega

/-- Finite logical copying preserves field encodings without assuming child
    liveness or a represented tree. Newly allocated roots use the exact final
    word-space bound; stopped old roots retain their original encoding. -/
theorem raw_logical_gc_encodings {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result)
    (sourceFields : ∀ index p q, src index=some (p,q) → Encodable p ∧ Encodable q)
    (heapFields : ∀ index p q, heap index=some (p,q) → Encodable p ∧ Encodable q)
    (encoded : Encodable pointer) (words : 32768+4*result.next≤4294967296) :
    (∀ index p q, result.heap index=some (p,q) → Encodable p ∧ Encodable q) ∧ Encodable result.root := by
  induction source with
  | atom h next symbol => exact ⟨heapFields,encoded⟩
  | old h next index old => exact ⟨heapFields,encoded⟩
  | @carFirst h next index p q rp rq bound found first second ihFirst ihSecond =>
    obtain ⟨pEncoded,qEncoded⟩:=sourceFields index p q found
    have grow:=logical_frontier second
    obtain ⟨pFields,pRoot⟩:=ihFirst heapFields pEncoded (by dsimp at words;omega)
    obtain ⟨qFields,qRoot⟩:=ihSecond pFields qEncoded (by dsimp at words;omega)
    refine ⟨?_,?_⟩
    · intro index u v cell
      by_cases same : index=rq.next
      · subst index
        have eq : (rp.root,rq.root)=(u,v) := by simpa [write] using cell
        cases eq
        exact ⟨pRoot,qRoot⟩
      · exact qFields index u v (by simpa [write,same,Ne.symm same] using cell)
    · change 32768+4*rq.next<4294967296
      dsimp at words
      omega
  | @cdrFirst h next index p q rp rq bound found second first ihSecond ihFirst =>
    obtain ⟨pEncoded,qEncoded⟩:=sourceFields index p q found
    have grow:=logical_frontier first
    obtain ⟨qFields,qRoot⟩:=ihSecond heapFields qEncoded (by dsimp at words;omega)
    obtain ⟨pFields,pRoot⟩:=ihFirst qFields pEncoded (by dsimp at words;omega)
    refine ⟨?_,?_⟩
    · intro index u v cell
      by_cases same : index=rp.next
      · subst index
        have eq : (rp.root,rq.root)=(u,v) := by simpa [write] using cell
        cases eq
        exact ⟨pRoot,qRoot⟩
      · exact pFields index u v (by simpa [write,same,Ne.symm same] using cell)
    · change 32768+4*rp.next<4294967296
      dsimp at words
      omega

/-- Renumbering never increases a cell index when mark≤base, so it retains
    every encodable field, including fields not dereferenced by the copier. -/
theorem raw_renumber_encoded {mark base : Nat} (order : mark≤base) {pointer : Ptr}
    (encoded : Encodable pointer) : Encodable (mapPtr (C.renumber mark base) pointer) := by
  cases pointer with
  | atom symbol => exact encoded
  | cell index =>
    change 32768+4*index<4294967296 at encoded
    change 32768+4*(C.renumber mark base index)<4294967296
    unfold C.renumber
    split <;> omega

/-- Exact compaction retains all old field encodings and renumbers copied
    fields. Global heap ordering and old-region child liveness are unnecessary. -/
theorem raw_compact_heap_encodings {heap : Heap} {mark base count : Nat} (order : mark≤base)
    (fields : ∀ index p q, heap index=some (p,q) → Encodable p ∧ Encodable q) :
    ∀ index p q, C.compactHeap heap mark base count index=some (p,q) → Encodable p ∧ Encodable q := by
  intro index p q found
  by_cases old : index<mark
  · rw [C.compactHeap_old heap mark base count index old] at found
    exact fields index p q found
  · by_cases inside : index<mark+count
    · simp only [C.compactHeap,ite_eq_right old,ite_eq_left inside] at found
      cases cell : heap (base+(index-mark)) with
      | none => simp [cell] at found
      | some pair =>
        rcases pair with ⟨u,v⟩
        have eq : (mapPtr (C.renumber mark base) u,mapPtr (C.renumber mark base) v)=(p,q) := by
          simpa only [cell,Option.map_some,Option.some.injEq,C.mapCell] using found
        cases eq
        obtain ⟨head,tail⟩:=fields _ u v cell
        exact ⟨raw_renumber_encoded order head,raw_renumber_encoded order tail⟩
    · simp [C.compactHeap,old,inside] at found

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_logical_gc_encodings
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_renumber_encoded
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_compact_heap_encodings
