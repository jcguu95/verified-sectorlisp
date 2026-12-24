import SectorLispWasm.CollectorEvaluatorState

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Source child tags and finite pointer indices, independent of machine execution. -/
def HeapPointerBounds (heap : Heap) (next : Nat) : Prop :=
  ∀ index p q, heap index=some (p,q) → CopyPtrValid next p ∧ CopyPtrValid next q

theorem copy_ptr_valid_mono {first next : Nat} {p : Ptr}
    (valid : CopyPtrValid first p) (bound : first≤next) : CopyPtrValid next p := by
  cases p <;> simp only [CopyPtrValid] at * <;> omega

theorem heap_pointer_bounds_mono {heap : Heap} {first next : Nat}
    (valid : HeapPointerBounds heap first) (bound : first≤next) : HeapPointerBounds heap next := by
  intro index p q found
  obtain ⟨hp,hq⟩:=valid index p q found
  exact ⟨copy_ptr_valid_mono hp bound,copy_ptr_valid_mono hq bound⟩

/-- ALL original logical GC orders retain valid atom tags and bounded source/scratch
children and roots. This proves a source invariant, not equivalence of their identities. -/
theorem logical_gc_pointer_bounds {src heap : Heap} {mark base next : Nat} {p : Ptr} {r : CopyResult}
    (run : LogicalGc src mark heap next p r) (source : CopySourceValid src base)
    (order : mark≤base) (lower : base≤next) (children : HeapPointerBounds heap next)
    (valid : CopyPtrValid base p) :
    next≤r.next ∧ HeapPointerBounds r.heap r.next ∧ CopyPtrValid r.next r.root := by
  induction run with
  | atom h n atom => exact ⟨Nat.le_refl _,children,valid⟩
  | old h n index old => exact ⟨Nat.le_refl _,children,by change index<n; omega⟩
  | @carFirst h n index p q rp rq newer found left right ihp ihq =>
    obtain ⟨_,vp,vq⟩:=source index p q found
    obtain ⟨lp,hp,rootp⟩:=ihp lower children vp
    obtain ⟨lq,hq,rootq⟩:=ihq (by omega) hp vq
    change n≤rq.next+1 ∧ HeapPointerBounds (write rq.heap rq.next (rp.root,rq.root)) (rq.next+1) ∧ CopyPtrValid (rq.next+1) (.cell rq.next)
    refine ⟨by omega,?_,by change rq.next<rq.next+1; omega⟩
    intro a u v cell
    by_cases same : a=rq.next
    · subst a
      simp only [write,if_pos rfl,Option.some.injEq] at cell
      cases cell
      exact ⟨copy_ptr_valid_mono rootp (by omega),copy_ptr_valid_mono rootq (by omega)⟩
    · simp only [write,if_neg same] at cell
      exact heap_pointer_bounds_mono hq (by omega) a u v cell
  | @cdrFirst h n index p q rp rq newer found right left ihq ihp =>
    obtain ⟨_,vp,vq⟩:=source index p q found
    obtain ⟨lq,hq,rootq⟩:=ihq lower children vq
    obtain ⟨lp,hp,rootp⟩:=ihp (by omega) hq vp
    change n≤rp.next+1 ∧ HeapPointerBounds (write rp.heap rp.next (rp.root,rq.root)) (rp.next+1) ∧ CopyPtrValid (rp.next+1) (.cell rp.next)
    refine ⟨by omega,?_,by change rp.next<rp.next+1; omega⟩
    intro a u v cell
    by_cases same : a=rp.next
    · subst a
      simp only [write,if_pos rfl,Option.some.injEq] at cell
      cases cell
      exact ⟨copy_ptr_valid_mono rootp (by omega),copy_ptr_valid_mono rootq (by omega)⟩
    · simp only [write,if_neg same] at cell
      exact heap_pointer_bounds_mono hp (by omega) a u v cell

/-- The collector's renumbering cannot increase a cell index when mark≤base. -/
theorem renumber_index_le {mark base index : Nat} (order : mark≤base) :
    C.renumber mark base index≤index := by
  unfold C.renumber
  split <;> omega

theorem copy_ptr_valid_encoded {env : CopyRuntime} {next : Nat} {p : Ptr}
    (valid : CopyPtrValid next p) (bound : next≤env.limit) : Encodable p := by
  cases p with
  | atom atom => exact valid
  | cell index =>
    have address:=env.addressBound
    change index<next at valid
    change 32768+4*index<4294967296
    unfold cellAddress at address
    omega

theorem renamed_pointer_encoded {env : CopyRuntime} {mark base next : Nat} {p : Ptr}
    (order : mark≤base) (valid : CopyPtrValid next p) (bound : next≤env.limit) :
    Encodable (mapPtr (C.renumber mark base) p) := by
  cases p with
  | atom atom => exact valid
  | cell index =>
    apply copy_ptr_valid_encoded (env:=env) (next:=next) (bound:=bound)
    change C.renumber mark base index<next
    have small:=renumber_index_le (index:=index) order
    change index<next at valid
    omega

/-- The SAME original compactHeap has encoded fields in both its unchanged old
prefix and relocated scratch suffix. No represented successor is assumed. -/
theorem compact_heap_encoded {env : CopyRuntime} {heap : Heap} {mark base next : Nat}
    (children : HeapPointerBounds heap next) (order : mark≤base) (bound : next≤env.limit) :
    ∀ index p q, C.compactHeap heap mark base (next-base) index=some (p,q) → Encodable p ∧ Encodable q := by
  intro index p q found
  by_cases old : index<mark
  · rw [C.compactHeap_old heap mark base (next-base) index old] at found
    obtain ⟨hp,hq⟩:=children index p q found
    exact ⟨copy_ptr_valid_encoded hp bound,copy_ptr_valid_encoded hq bound⟩
  · by_cases inRange : index<mark+(next-base)
    · simp only [C.compactHeap,if_neg old,if_pos inRange] at found
      cases cell : heap (base+(index-mark)) with
      | none => simp [cell] at found
      | some pair =>
        rcases pair with ⟨u,v⟩
        have fields : (mapPtr (C.renumber mark base) u,mapPtr (C.renumber mark base) v)=(p,q) := by
          simpa only [cell,Option.map_some,C.mapCell,Option.some.injEq] using found
        cases fields
        obtain ⟨hu,hv⟩:=children _ u v cell
        exact ⟨renamed_pointer_encoded order hu bound,renamed_pointer_encoded order hv bound⟩
    · simp [C.compactHeap,old,inRange] at found

/-- Actual returned state supplies width/resources; SOURCE logical collection
supplies all relocated child/root encoding, for BOTH original collection orders. -/
theorem collected_source_memory {env : CopyRuntime} {src : Heap} {mark base next fuel : Nat}
    {p root : Ptr} {out : Heap} {steps : I32} {s : StoreRecord} {m : Memory}
    (source : C.HeapCollect mark src base p out next root) (validSource : CopySourceValid src base)
    (valid : CopyPtrValid base p) (order : mark≤base)
    (scratchBound : ∀ r, LogicalGc src mark src base p r → r.next≤env.limit)
    (post : CollectedState env out next fuel steps s m) :
    AssocMemory out next m ∧ Encodable root := by
  cases source with
  | @run r run =>
    have initial : HeapPointerBounds src base := fun index u v found => (validSource index u v found).2
    obtain ⟨_,children,rootValid⟩:=logical_gc_pointer_bounds run validSource order (Nat.le_refl _) initial valid
    have cap:=scratchBound r run
    exact ⟨post.toAssocMemory (compact_heap_encoded children order cap),renamed_pointer_encoded order rootValid cap⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_ptr_valid_mono
#print axioms SectorLisp.WasmBridge.heap_pointer_bounds_mono
#print axioms SectorLisp.WasmBridge.logical_gc_pointer_bounds
#print axioms SectorLisp.WasmBridge.renumber_index_le
#print axioms SectorLisp.WasmBridge.copy_ptr_valid_encoded
#print axioms SectorLisp.WasmBridge.renamed_pointer_encoded
#print axioms SectorLisp.WasmBridge.compact_heap_encoded
#print axioms SectorLisp.WasmBridge.collected_source_memory
