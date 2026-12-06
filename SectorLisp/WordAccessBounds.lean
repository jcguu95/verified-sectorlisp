import SectorLisp.WordMeterBounds
import SectorLisp.GcActualBounds

namespace SectorLisp.Word
open C

theorem live_ptr_int32 {next : Nat} {p : Ptr} (capacity : next ≤ 8192)
    (live : OldPtr next p) (atoms : PtrAtoms 2147483647 p) : Int32Safe (encodePtr p) := by
  cases p with
  | atom s => change s ≤ 2147483647 at atoms; change Int32Safe (s : Int); unfold Int32Safe; constructor <;> omega
  | cell a => exact cellAddress_int32 (by change a < next at live; omega)

/-- Concrete Field loads from a live cons have RAM addresses and bounded values.
The value bounds follow from heap fields, not from an assumed read trace. -/
theorem fields_checked {st : State} {h : Lisp.State} (matched : Matches st h)
    (valid : Lisp.Valid h) (capacity : h.next ≤ 8192) (atoms : HeapAtoms 2147483647 h.heap)
    {object : Ptr} (live : OldPtr h.next object) {p q : Int}
    (fields : Fields st.memory (encodePtr object) p q) :
    Events32 [.read (encodePtr object) p, .read (encodePtr object + 1) q] ∧
      (∀ event : Access, event ∈ [.read (encodePtr object) p, .read (encodePtr object + 1) q] →
        -16384 ≤ event.address ∧ event.address < 16384) := by
  obtain ⟨u, v, found, ep, eq, lu, lv⟩ := fields_decode matched valid live fields
  have bounds := Lisp.fetch_atoms atoms found
  have safeP : Int32Safe p := by rw [ep]; exact live_ptr_int32 capacity lu bounds.1
  have safeQ : Int32Safe q := by rw [eq]; exact live_ptr_int32 capacity lv bounds.2
  cases object with
  | atom s => have negative := fields.1; change (s : Int) < 0 at negative; omega
  | cell a =>
    have cellCap : a < 8192 := by change a < h.next at live; omega
    have safeA := cellAddress_int32 cellCap
    have safeB := cdrAddress_int32 cellCap
    refine ⟨events32_cons (event := .read (encodePtr (.cell a)) p) ⟨safeA, safeP⟩
      (events32_cons (event := .read (encodePtr (.cell a) + 1) q) ⟨safeB, safeQ⟩ events32_nil), ?_⟩
    intro event member
    have cases : event = Access.read (encodePtr (.cell a)) p ∨ event = Access.read (encodePtr (.cell a) + 1) q := by
      simpa using member
    rcases cases with rfl | rfl <;> simp only [Access.address, encodePtr] <;>
      unfold cellAddress <;> constructor <;> omega

theorem cons_checked {st : State} {h : Lisp.State} (matched : Matches st h)
    (capacity : h.next + 1 ≤ 8192) {p q : Ptr} (lp : OldPtr h.next p) (lq : OldPtr h.next q)
    (ap : PtrAtoms 2147483647 p) (aq : PtrAtoms 2147483647 q) :
    Cons32 st.cx (encodePtr p) (encodePtr q) 0 ∧
      Events32 (consAccess st.cx (encodePtr p) (encodePtr q)) ∧
      (∀ event, event ∈ consAccess st.cx (encodePtr p) (encodePtr q) →
        -16384 ≤ event.address ∧ event.address < 16384) := by
  have safeP := live_ptr_int32 (by omega : h.next ≤ 8192) lp ap
  have safeQ := live_ptr_int32 (by omega : h.next ≤ 8192) lq aq
  have checked : Cons32 st.cx (encodePtr p) (encodePtr q) 0 := by
    rw [matched.1]
    simpa only [Int.sub_self] using cons32_from_capacity (mark := h.next) (base := h.next)
      (Nat.le_refl _) (Nat.le_refl _) capacity safeP safeQ
  refine ⟨checked, consAccess_int32 checked, ?_⟩
  intro event member
  have cases : event = .write (st.cx - 1) (encodePtr q) ∨ event = .write (st.cx - 2) (encodePtr p) := by
    simpa [consAccess] using member
  rcases cases with rfl | rfl <;> simp only [Access.address] <;>
    rw [matched.1] <;> unfold frontier <;> constructor <;> omega

end SectorLisp.Word

#print axioms SectorLisp.Word.live_ptr_int32
#print axioms SectorLisp.Word.fields_checked
#print axioms SectorLisp.Word.cons_checked
