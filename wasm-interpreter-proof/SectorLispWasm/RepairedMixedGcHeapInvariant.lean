import SectorLispWasm.RepairedRecordHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC
open C

structure CopyState (src : Heap) (mark base : Nat) (h : Heap) (next : Nat) : Prop where
  valid : HeapInvariant h next
  agree : OldAgree src h mark
  region : RegionClosed h mark base next

structure LogicalSummary (src : Heap) (mark base : Nat) (h : Heap) (next : Nat)
    (v : Value) (r : CopyResult) : Prop where
  state : CopyState src mark base r.heap r.next
  extension : Extends h r.heap
  lower : next ≤ r.next
  upper : r.next ≤ next + v.cells
  allowed : Allowed mark base r.next r.root
  tree : Represents r.heap r.root v

theorem logical_finish_summary {src : Heap} {mark base : Nat} {h kHeap : Heap}
    {next n : Nat} {p q : Ptr} {x y : Value} (order : mark ≤ base) (hn : base ≤ n)
    (state : CopyState src mark base kHeap n) (extension : Extends h kHeap)
    (lower : next ≤ n) (upper : n ≤ next + x.cells + y.cells)
    (hp : Allowed mark base n p) (hq : Allowed mark base n q)
    (vp : Represents kHeap p x) (vq : Represents kHeap q y) :
    LogicalSummary src mark base h next (.cons x y)
      ⟨write kHeap n (p, q), n + 1, .cell n⟩ := by
  have fresh := state.valid.fresh n (Nat.le_refl _)
  have ext := write_extends fresh (p, q)
  refine ⟨⟨heapInvariant_write state.valid (allowed_oldPtr order hn hp) (allowed_oldPtr order hn hq),
    ?_, regionClosed_write state.region order hn (allowed_mono (by omega) hp)
      (allowed_mono (by omega) hq)⟩,
    extends_trans extension ext, by change next ≤ n + 1; omega, ?_,
    Or.inr ⟨hn, by change n < n + 1; omega⟩,
    .cons (write_here kHeap n (p, q)) (represents_mono ext vp) (represents_mono ext vq)⟩
  · intro a ha
    have ne : a ≠ n := by omega
    simp only [write, ite_eq_right ne]
    exact state.agree a ha
  · change n + 1 ≤ next + (Value.cons x y).cells
    simp only [Value.cells]
    omega

/-- All finite logical collector executions, including mixed orders, derive
validity and representation from the input invariant. No word-memory witness or
postcondition is assumed in the operational relation. -/
theorem logical_gc_summary {src : Heap} {mark base : Nat}
    (closed : OldClosed src mark) (order : mark ≤ base) {h next p r}
    (run : LogicalGc src mark h next p r) :
    ∀ v, Represents src p v → base ≤ next → CopyState src mark base h next →
      LogicalSummary src mark base h next v r := by
  induction run with
  | atom h next s =>
    intro v hv hn state
    cases hv
    exact ⟨state, extends_refl _, Nat.le_refl _, by simp [Value.cells], trivial, .atom s⟩
  | old h next a old =>
    intro v hv hn state
    exact ⟨state, extends_refl _, Nat.le_refl _, by change next ≤ next + v.cells; omega,
      Or.inl old, represents_old closed state.agree hv old⟩
  | @carFirst h next a p q rp rq new hc runp runq ihp ihq =>
    intro v hv hn state
    cases hv with
    | @cons a p' q' x y hc' hp hq =>
      have fields := Option.some.inj (hc.symm.trans hc')
      cases fields
      have sp := ihp x hp hn state
      have hnp : base ≤ rp.next := by have := sp.lower; omega
      have sq := ihq y hq hnp sp.state
      exact logical_finish_summary order (by have := sq.lower; omega) sq.state
        (extends_trans sp.extension sq.extension) (by have := sp.lower; have := sq.lower; omega)
        (by have := sp.upper; have := sq.upper; omega)
        (allowed_mono sq.lower sp.allowed) sq.allowed
        (represents_mono sq.extension sp.tree) sq.tree
  | @cdrFirst h next a p q rp rq new hc runq runp ihq ihp =>
    intro v hv hn state
    cases hv with
    | @cons a p' q' x y hc' hp hq =>
      have fields := Option.some.inj (hc.symm.trans hc')
      cases fields
      have sq := ihq y hq hn state
      have hnq : base ≤ rq.next := by have := sq.lower; omega
      have sp := ihp x hp hnq sq.state
      exact logical_finish_summary order (by have := sp.lower; omega) sp.state
        (extends_trans sq.extension sp.extension) (by have := sq.lower; have := sp.lower; omega)
        (by have := sq.upper; have := sp.upper; omega)
        sp.allowed (allowed_mono sp.lower sq.allowed)
        sp.tree (represents_mono sp.extension sq.tree)

/-- Language collection restores a valid state and keeps all caller identities
below its saved mark, independently of its operational order choices. -/
theorem heapCollect_valid {mark : Nat} {h h' : Heap} {base next' : Nat} {p root' : Ptr}
    (run : HeapCollect mark h base p h' next' root') (valid : HeapInvariant h base)
    (order : mark ≤ base) (live : OldPtr base p) :
    HeapInvariant h' next' ∧ mark ≤ next' ∧ OldPtr next' root' ∧
      OldAgree h h' mark ∧ (∃ v, Represents h p v ∧ Represents h' root' v) := by
  cases run with
  | @run r logical =>
    obtain ⟨v, hv⟩ := heapInvariant_represents valid live
    have closed := heapOrdered_oldClosed valid.ordered mark
    have summary := logical_gc_summary closed order logical v hv (Nat.le_refl _)
      ⟨valid, fun _ _ => rfl, regionClosed_initial closed⟩
    have countEq : base + (r.next - base) = r.next := by have := summary.lower; omega
    have vr : HeapInvariant r.heap (base + (r.next - base)) := by rw [countEq]; exact summary.state.valid
    have cr : RegionClosed r.heap mark base (base + (r.next - base)) := by
      rw [countEq]; exact summary.state.region
    have ar : Allowed mark base (base + (r.next - base)) r.root := by
      rw [countEq]; exact summary.allowed
    refine ⟨compactHeap_invariant order vr cr, by omega, compactHeap_root_live ar, ?_,
      v, hv, compactHeap_represents order summary.state.valid.ordered
        (regionRep_of_represents summary.state.region summary.lower summary.tree summary.allowed)⟩
    intro a ha
    exact (compactHeap_oldAgree r.heap mark base (r.next - base) a ha).trans (summary.state.agree a ha)

end SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC.logical_gc_summary
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC.heapCollect_valid
