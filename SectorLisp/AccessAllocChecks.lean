import SectorLisp.AccessChecks

namespace SectorLisp.Word.Traced
open C Metered

theorem cons_safe {st : State} {h : Lisp.State} (matched : Matches st h)
    (capacity : h.next + 1 ≤ 8192) {p q : Ptr} (lp : OldPtr h.next p) (lq : OldPtr h.next q)
    (ap : PtrAtoms 2147483647 p) (aq : PtrAtoms 2147483647 q) :
    SafeAccesses (consAccess st.cx (encodePtr p) (encodePtr q)) := by
  have checked := cons_checked matched capacity lp lq ap aq
  exact ⟨checked.2.1, checked.2.2⟩

/-- Existing semantic invariants derive all intermediate facts used by traced
allocation checks; no intermediate heap validity or output-atom bound is assumed. -/
theorem buildTree_restores {st value st' result meter accesses}
    (run : BuildTree st value st' result meter accesses) {h : Lisp.State}
    (matched : Matches st h) (valid : Lisp.Valid h)
    (atoms : HeapAtoms 2147483647 h.heap) (input : ValueAtoms 2147483647 value) :
    ∃ h' p, Matches st' h' ∧ Lisp.Valid h' ∧ Lisp.Keeps h h' ∧ result = encodePtr p ∧
      OldPtr h'.next p ∧ HeapAtoms 2147483647 h'.heap ∧ PtrAtoms 2147483647 p := by
  obtain ⟨h', p, built, matched', encoded⟩ := Word.buildTree_refines
    (Metered.buildTree_erases (buildTree_erases run)) h matched valid
  obtain ⟨valid', kept, live, tree⟩ := Lisp.buildTree_valid built valid
  have bounds := Lisp.buildTree_atoms built atoms input
  exact ⟨h', p, matched', valid', kept, encoded, live, bounds.1, bounds.2⟩

theorem pairlis_restores {st params args env st' result meter accesses}
    (run : Pairlis st params args env st' result meter accesses)
    (h : Lisp.State) (parameters arguments environment : Ptr)
    (matched : Matches st h) (valid : Lisp.Valid h) (ep : params = encodePtr parameters)
    (eq : args = encodePtr arguments) (ee : env = encodePtr environment)
    (lp : OldPtr h.next parameters) (lq : OldPtr h.next arguments) (le : OldPtr h.next environment)
    (atoms : HeapAtoms 2147483647 h.heap) (envAtoms : PtrAtoms 2147483647 environment) :
    ∃ h' p, Matches st' h' ∧ Lisp.Valid h' ∧ Lisp.Keeps h h' ∧ result = encodePtr p ∧
      OldPtr h'.next p ∧ HeapAtoms 2147483647 h'.heap ∧ PtrAtoms 2147483647 p := by
  obtain ⟨h', p, paired, matched', encoded⟩ := Word.pairlis_refines
    (Metered.pairlis_erases (pairlis_erases run)) h parameters arguments environment
      matched valid ep eq ee lp lq le
  obtain ⟨valid', kept, live⟩ := Lisp.pairlis_valid paired valid lp lq le
  have bounds := Lisp.pairlis_atoms paired atoms envAtoms
  exact ⟨h', p, matched', valid', kept, encoded, live, bounds.1, bounds.2⟩

/-- All object READ allocation writes follow from its input value atoms and one
initial cumulative budget, including the child results kept across recursion. -/
theorem buildTree_safe {st value st' result meter accesses}
    (run : BuildTree st value st' result meter accesses) :
    ∀ h : Lisp.State, Matches st h → Lisp.Valid h → HeapAtoms 2147483647 h.heap →
      ValueAtoms 2147483647 value → Budget h meter → SafeAccesses accesses := by
  induction run with
  | atom st s => intros; exact safe_nil
  | @cons st st1 st2 x y p q mp mq ap aq hp hq ihp ihq =>
    intro h matched valid atoms input budget
    change Budget h (seq mp (seq mq (consMeter st2.cx))) at budget
    have left := ihp h matched valid atoms input.1 (budget_seq_left budget)
    obtain ⟨h1, p', matched1, valid1, kept1, ep, lp, atoms1, rootP⟩ :=
      buildTree_restores hp matched valid atoms input.1
    have remainder := budget_seq_right matched matched1
      (buildTree_within (buildTree_erases hp) (matched_nonpositive matched)) budget
    have right := ihq h1 matched1 valid1 atoms1 input.2 (budget_seq_left remainder)
    obtain ⟨h2, q', matched2, valid2, kept2, eq, lq, atoms2, rootQ⟩ :=
      buildTree_restores hq matched1 valid1 atoms1 input.2
    have lastBudget := budget_seq_right matched1 matched2
      (buildTree_within (buildTree_erases hq) (matched_nonpositive matched1)) remainder
    have last := cons_safe matched2 (budget_cons lastBudget) (oldPtr_mono kept2.1 lp) lq rootP rootQ
    simpa only [ep, eq] using safe_append (safe_append left right) last

/-- Each Pairlis order is checked against its own chronological trace. Residual
budgets and caller fields/roots are derived across both allocations and recursion. -/
theorem pairlis_safe {st params args env st' result meter accesses}
    (run : Pairlis st params args env st' result meter accesses) :
    ∀ (h : Lisp.State) (parameters arguments environment : Ptr), Matches st h → Lisp.Valid h →
      params = encodePtr parameters → args = encodePtr arguments → env = encodePtr environment →
      OldPtr h.next parameters → OldPtr h.next arguments → OldPtr h.next environment →
      HeapAtoms 2147483647 h.heap → PtrAtoms 2147483647 environment → Budget h meter →
      SafeAccesses accesses := by
  induction run with
  | nil st args env => intros; exact safe_nil
  | @bindingFirst st st1 st2 params args env p ps q qs tail meter accesses fp fq allocated rest ih =>
    intro h parameters arguments environment matched valid ep0 eq0 ee lp0 lq0 le atoms envAtoms budget
    change Budget h (seq (consMeter st.cx) (seq meter (consMeter st2.cx))) at budget
    rw [ep0] at fp
    rw [eq0] at fq
    obtain ⟨p', ps', foundp, ep, eps, lp, lps⟩ := fields_decode matched valid lp0 fp
    obtain ⟨q', qs', foundq, eq, eqs, lq, lqs⟩ := fields_decode matched valid lq0 fq
    have bp := Lisp.fetch_atoms atoms foundp
    have bq := Lisp.fetch_atoms atoms foundq
    have fieldsP := fields_safe matched valid (budget_current budget) atoms lp0 fp
    have fieldsQ := fields_safe matched valid (budget_current budget) atoms lq0 fq
    have first := cons_safe matched (budget_cons (budget_seq_left budget)) lp lq bp.1 bq.1
    subst st1
    have allocatedMatches := alloc_matches matched p' q'
    have matched1 : Matches (alloc st p q) (Lisp.alloc h p' q') := by rw [ep, eq]; exact allocatedMatches.1
    have valid1 := Lisp.alloc_valid valid lp lq
    have kept1 := Lisp.alloc_keeps h p' q'
    have atoms1 := heapAtoms_write (next := h.next) atoms bp.1 bq.1
    have remainder := budget_seq_right matched matched1 (within_cons st.cx (matched_nonpositive matched)) budget
    have recursive := ih (Lisp.alloc h p' q') ps' qs' environment matched1 valid1 eps eqs ee
      (oldPtr_mono kept1.1 lps) (oldPtr_mono kept1.1 lqs) (oldPtr_mono kept1.1 le)
      atoms1 envAtoms (budget_seq_left remainder)
    obtain ⟨h2, tail', matched2, valid2, kept2, et, lt, atoms2, rootTail⟩ :=
      pairlis_restores rest (Lisp.alloc h p' q') ps' qs' environment matched1 valid1 eps eqs ee
        (oldPtr_mono kept1.1 lps) (oldPtr_mono kept1.1 lqs) (oldPtr_mono kept1.1 le) atoms1 envAtoms
    have lastBudget := budget_seq_right matched1 matched2
      (pairlis_within (pairlis_erases rest) (matched_nonpositive matched1)) remainder
    have bindingLive : OldPtr (Lisp.alloc h p' q').next (.cell h.next) := by
      change h.next < h.next + 1
      omega
    have last := cons_safe matched2 (budget_cons lastBudget)
      (oldPtr_mono kept2.1 bindingLive) lt trivial rootTail
    have firstRoot : st.cx - 2 = encodePtr (.cell h.next) := allocatedMatches.2
    simpa only [ep0, eq0, ep, eq, et, firstRoot] using
      safe_append (safe_append (safe_append (safe_append fieldsP fieldsQ) first) recursive) last
  | @tailFirst st st1 params args env p ps q qs tail meter accesses fp fq rest ih =>
    intro h parameters arguments environment matched valid ep0 eq0 ee lp0 lq0 le atoms envAtoms budget
    change Budget h (seq meter (seq (consMeter st1.cx) (consMeter (st1.cx - 2)))) at budget
    rw [ep0] at fp
    rw [eq0] at fq
    obtain ⟨p', ps', foundp, ep, eps, lp, lps⟩ := fields_decode matched valid lp0 fp
    obtain ⟨q', qs', foundq, eq, eqs, lq, lqs⟩ := fields_decode matched valid lq0 fq
    have bp := Lisp.fetch_atoms atoms foundp
    have bq := Lisp.fetch_atoms atoms foundq
    have fieldsP := fields_safe matched valid (budget_current budget) atoms lp0 fp
    have fieldsQ := fields_safe matched valid (budget_current budget) atoms lq0 fq
    have recursive := ih h ps' qs' environment matched valid eps eqs ee lps lqs le atoms envAtoms
      (budget_seq_left budget)
    obtain ⟨h1, tail', matched1, valid1, kept1, et, lt, atoms1, rootTail⟩ :=
      pairlis_restores rest h ps' qs' environment matched valid eps eqs ee lps lqs le atoms envAtoms
    have remainder := budget_seq_right matched matched1
      (pairlis_within (pairlis_erases rest) (matched_nonpositive matched)) budget
    have first := cons_safe matched1 (budget_cons (budget_seq_left remainder))
      (oldPtr_mono kept1.1 lp) (oldPtr_mono kept1.1 lq) bp.1 bq.1
    have allocatedMatches := alloc_matches matched1 p' q'
    have matched2 : Matches (alloc st1 p q) (Lisp.alloc h1 p' q') := by rw [ep, eq]; exact allocatedMatches.1
    have lastBudget := budget_seq_right matched1 matched2
      (within_cons st1.cx (matched_nonpositive matched1)) remainder
    have bindingLive : OldPtr (Lisp.alloc h1 p' q').next (.cell h1.next) := by
      change h1.next < h1.next + 1
      omega
    have kept2 := Lisp.alloc_keeps h1 p' q'
    have last := cons_safe matched2 (budget_cons lastBudget) bindingLive
      (oldPtr_mono kept2.1 lt) trivial rootTail
    have firstRoot : st1.cx - 2 = encodePtr (.cell h1.next) := allocatedMatches.2
    have last' : SafeAccesses (consAccess (st1.cx - 2) (encodePtr (.cell h1.next)) (encodePtr tail')) := last
    simpa only [ep0, eq0, ep, eq, et, firstRoot] using
      safe_append (safe_append (safe_append (safe_append fieldsP fieldsQ) recursive) first) last'

end SectorLisp.Word.Traced

#print axioms SectorLisp.Word.Traced.cons_safe
#print axioms SectorLisp.Word.Traced.buildTree_restores
#print axioms SectorLisp.Word.Traced.pairlis_restores
#print axioms SectorLisp.Word.Traced.buildTree_safe
#print axioms SectorLisp.Word.Traced.pairlis_safe
