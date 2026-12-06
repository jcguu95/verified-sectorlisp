import SectorLisp.AccessRun

namespace SectorLisp.Word.Traced
open C Metered

/-- Address bounds refer to the complete finite word RAM, and event values fit
the declared signed C integer range. This does not certify physical stack/I/O. -/
def SafeAccesses (accesses : List Access) : Prop := Events32 accesses ∧
  ∀ event, event ∈ accesses → -16384 ≤ event.address ∧ event.address < 16384

theorem safe_nil : SafeAccesses [] := ⟨events32_nil, by intro event member; cases member⟩

theorem safe_append {a b : List Access} (ha : SafeAccesses a) (hb : SafeAccesses b) :
    SafeAccesses (a ++ b) := by
  refine ⟨events32_append ha.1 hb.1, ?_⟩
  intro event member
  rcases List.mem_append.mp member with left | right
  · exact ha.2 event left
  · exact hb.2 event right

theorem fields_safe {st : State} {h : Lisp.State} (matched : Matches st h)
    (valid : Lisp.Valid h) (capacity : h.next ≤ 8192) (atoms : HeapAtoms 2147483647 h.heap)
    {object : Ptr} (live : OldPtr h.next object) {p q : Int}
    (fields : Fields st.memory (encodePtr object) p q) :
    SafeAccesses (fieldAccess (encodePtr object) p q) := fields_checked matched valid capacity atoms live fields

/-- All Assoc loads are checked from the original environment and heap. No
recursive environment validity or read-value contract is supplied separately. -/
theorem assoc_safe {m x env result frames accesses}
    (run : Assoc m x env result frames accesses) :
    ∀ (h : Lisp.State) (environment : Ptr), SourceLayout m h.heap → Lisp.Valid h →
      h.next ≤ 8192 → HeapAtoms 2147483647 h.heap → env = encodePtr environment →
      OldPtr h.next environment → SafeAccesses accesses := by
  induction run with
  | nil => intros; exact safe_nil
  | @hit env binding tail value fields bindingFields =>
    intro h environment layout valid capacity atoms encoded live
    have matched : Matches (⟨m, frontier h.next⟩ : State) h := ⟨rfl, layout⟩
    rw [encoded] at fields
    obtain ⟨b, t, found, eqb, eqt, liveb, livet⟩ := fields_decode matched valid live fields
    have first := fields_safe matched valid capacity atoms live fields
    rw [eqb] at bindingFields
    have second := fields_safe matched valid capacity atoms liveb bindingFields
    simpa only [encoded, eqb] using safe_append first second
  | @miss env binding tail key value result frames accesses fields bindingFields different rest ih =>
    intro h environment layout valid capacity atoms encoded live
    have matched : Matches (⟨m, frontier h.next⟩ : State) h := ⟨rfl, layout⟩
    rw [encoded] at fields
    obtain ⟨b, t, found, eqb, eqt, liveb, livet⟩ := fields_decode matched valid live fields
    have first := fields_safe matched valid capacity atoms live fields
    rw [eqb] at bindingFields
    have second := fields_safe matched valid capacity atoms liveb bindingFields
    have remaining := ih h t layout valid capacity atoms eqt livet
    simpa only [encoded, eqb] using safe_append (safe_append first second) remaining

/-- PRINT's object-tree traversal has safe actual heap loads. Symbol strings and
character/environment operations are not part of this tree-reader theorem. -/
theorem readTree_safe {m x v accesses} (run : ReadTree m x v accesses) :
    ∀ (h : Lisp.State) (object : Ptr), SourceLayout m h.heap → Lisp.Valid h →
      h.next ≤ 8192 → HeapAtoms 2147483647 h.heap → x = encodePtr object →
      OldPtr h.next object → SafeAccesses accesses := by
  induction run with
  | atom s => intros; exact safe_nil
  | @cons x p q u v ap aq fields hp hq ihp ihq =>
    intro h object layout valid capacity atoms encoded live
    have matched : Matches (⟨m, frontier h.next⟩ : State) h := ⟨rfl, layout⟩
    rw [encoded] at fields
    obtain ⟨p', q', found, eqp, eqq, livep, liveq⟩ := fields_decode matched valid live fields
    have first := fields_safe matched valid capacity atoms live fields
    have left := ihp h p' layout valid capacity atoms eqp livep
    have right := ihq h q' layout valid capacity atoms eqq liveq
    rw [encoded]
    exact safe_append (safe_append first left) right

/-- Safety of this exact collector trace, including its supplied GC order
choices and actual overlapping move trace, rather than an existentially chosen
alternative trace with the same final state. -/
theorem collect_safe {mark st x st' result meter accesses}
    (run : Collect mark st x st' result meter accesses) {h : Lisp.State} {p : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h) (order : mark ≤ h.next)
    (input : x = encodePtr p) (live : OldPtr h.next p)
    (atoms : HeapAtoms 2147483647 h.heap) (root : PtrAtoms 2147483647 p)
    (budget : Budget h meter) : SafeAccesses accesses := by
  cases run with
  | @run out gcEvents moveEvents peak count gc counter moved =>
    change h.next + count ≤ 8192 at budget
    obtain ⟨v, tree⟩ := heapInvariant_represents valid live
    have fit := (valueAtoms_int32 v).mp (heapAtoms_tree atoms root tree)
    have closed := heapOrdered_oldClosed valid.ordered mark
    have scratchCx : out.cx = frontier (h.next + count) := by
      rw [counter, matched.1]
      unfold frontier
      simp only [Int.natCast_add]
      omega
    have lower : -16384 ≤ out.cx := by rw [scratchCx]; unfold frontier; omega
    have raw := gc
    rw [matched.1, input] at raw
    have checked := gc_int32_actual matched.2 closed order valid.fresh tree fit raw lower
    have ram := (gc_ram_actual matched.2 closed order valid.fresh tree raw lower).2
    have values := gc_scratch_values32 valid matched.2 order atoms live root raw scratchCx budget
    rw [← matched.1] at values
    have moveOrder : st.cx ≤ frontier mark := by rw [matched.1]; unfold frontier; omega
    have castTwo : ((2 : Nat) : Int) = 2 := by decide
    have moveLower : -16384 ≤ st.cx - (2 * count : Nat) := by
      rw [counter] at lower
      simpa only [Int.natCast_mul, castTwo] using lower
    have moveUpper : frontier mark ≤ 16384 := by unfold frontier; omega
    exact safe_append ⟨checked_gc_events checked, ram⟩
      ⟨moveRun_events32 moved moveOrder moveLower moveUpper values,
        moveRun_ram moved moveOrder moveLower moveUpper⟩

end SectorLisp.Word.Traced

#print axioms SectorLisp.Word.Traced.safe_append
#print axioms SectorLisp.Word.Traced.fields_safe
#print axioms SectorLisp.Word.Traced.assoc_safe
#print axioms SectorLisp.Word.Traced.readTree_safe
#print axioms SectorLisp.Word.Traced.collect_safe
