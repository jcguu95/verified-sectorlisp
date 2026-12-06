import SectorLisp.EvalAtoms
import SectorLisp.HeapTreeBounds

namespace SectorLisp.Word
open C

/-- Returned roots retain both exact identity and a finite resource tree.
This is partial correctness of successful evaluation, not Lisp termination. -/
structure BoundedResult (st : State) (h : Lisp.State) (word : Int) (p : Ptr) : Prop where
  matched : Matches st h
  exactRoot : word = encodePtr p
  valid : Lisp.Valid h
  live : OldPtr h.next p
  heapAtoms : HeapAtoms 2147483647 h.heap
  rootAtoms : PtrAtoms 2147483647 p
  tree : ∃ v, Represents h.heap p v ∧ CRepresents st.memory word v ∧
    AtomsFit32 v ∧ v.cells < 2 ^ h.next ∧ v.depth ≤ h.next

theorem bounded_result {st h word p} (matched : Matches st h)
    (exactRoot : word = encodePtr p) (valid : Lisp.Valid h) (live : OldPtr h.next p)
    (atoms : HeapAtoms 2147483647 h.heap) (root : PtrAtoms 2147483647 p) :
    BoundedResult st h word p := by
  obtain ⟨v, tree, fit, cells, depth⟩ := live_tree_resource_bound valid atoms live root
  refine ⟨matched, exactRoot, valid, live, atoms, root, v, tree, ?_, fit, cells, depth⟩
  rw [exactRoot]
  exact tree_encode matched.2 tree

theorem eval_bounded (cfg : Lisp.Builtins) (truth : cfg.truth ≤ 2147483647)
    {st st' : State} {x0 x1 result : Int} {events}
    (run : Eval cfg st x0 x1 st' result events)
    {h : Lisp.State} {expression environment : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h)
    (eq0 : x0 = encodePtr expression) (live0 : OldPtr h.next expression)
    (eq1 : x1 = encodePtr environment) (live1 : OldPtr h.next environment)
    (atoms : HeapAtoms 2147483647 h.heap) (envAtoms : PtrAtoms 2147483647 environment)
    (reads : Lisp.ReadAtoms 2147483647 events) :
    ∃ h' p, Lisp.Eval cfg h expression environment h' p events ∧ Lisp.Keeps h h' ∧
      BoundedResult st' h' result p := by
  obtain ⟨h', p, evaluated, matched', rootEq⟩ :=
    eval_refines cfg run h expression environment matched valid eq0 eq1 live0 live1
  obtain ⟨valid', kept, live'⟩ := Lisp.eval_valid cfg evaluated valid live0 live1
  have bounded := Lisp.eval_atoms cfg 2147483647 truth evaluated atoms envAtoms reads
  exact ⟨h', p, evaluated, kept,
    bounded_result matched' rootEq valid' live' bounded.1 bounded.2⟩

theorem evlis_bounded (cfg : Lisp.Builtins) (truth : cfg.truth ≤ 2147483647)
    {st st' : State} {x0 x1 result : Int} {events}
    (run : Evlis cfg st x0 x1 st' result events)
    {h : Lisp.State} {arguments environment : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h)
    (eq0 : x0 = encodePtr arguments) (live0 : OldPtr h.next arguments)
    (eq1 : x1 = encodePtr environment) (live1 : OldPtr h.next environment)
    (atoms : HeapAtoms 2147483647 h.heap) (envAtoms : PtrAtoms 2147483647 environment)
    (reads : Lisp.ReadAtoms 2147483647 events) :
    ∃ h' p, Lisp.Evlis cfg h arguments environment h' p events ∧ Lisp.Keeps h h' ∧
      BoundedResult st' h' result p := by
  obtain ⟨h', p, evaluated, matched', rootEq⟩ :=
    evlis_refines cfg run h arguments environment matched valid eq0 eq1 live0 live1
  obtain ⟨valid', kept, live'⟩ := Lisp.evlis_valid cfg evaluated valid live0 live1
  have bounded := Lisp.evlis_atoms cfg 2147483647 truth evaluated atoms envAtoms reads
  exact ⟨h', p, evaluated, kept,
    bounded_result matched' rootEq valid' live' bounded.1 bounded.2⟩

theorem evcon_bounded (cfg : Lisp.Builtins) (truth : cfg.truth ≤ 2147483647)
    {st st' : State} {x0 x1 result : Int} {events}
    (run : Evcon cfg st x0 x1 st' result events)
    {h : Lisp.State} {conditions environment : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h)
    (eq0 : x0 = encodePtr conditions) (live0 : OldPtr h.next conditions)
    (eq1 : x1 = encodePtr environment) (live1 : OldPtr h.next environment)
    (atoms : HeapAtoms 2147483647 h.heap) (envAtoms : PtrAtoms 2147483647 environment)
    (reads : Lisp.ReadAtoms 2147483647 events) :
    ∃ h' p, Lisp.Evcon cfg h conditions environment h' p events ∧ Lisp.Keeps h h' ∧
      BoundedResult st' h' result p := by
  obtain ⟨h', p, evaluated, matched', rootEq⟩ :=
    evcon_refines cfg run h conditions environment matched valid eq0 eq1 live0 live1
  obtain ⟨valid', kept, live'⟩ := Lisp.evcon_valid cfg evaluated valid live0 live1
  have bounded := Lisp.evcon_atoms cfg 2147483647 truth evaluated atoms envAtoms reads
  exact ⟨h', p, evaluated, kept,
    bounded_result matched' rootEq valid' live' bounded.1 bounded.2⟩

theorem apply_bounded (cfg : Lisp.Builtins) (truth : cfg.truth ≤ 2147483647)
    {st st' : State} {x0 x1 x2 result : Int} {events}
    (run : Apply cfg st x0 x1 x2 st' result events)
    {h : Lisp.State} {function arguments environment : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h)
    (eq0 : x0 = encodePtr function) (live0 : OldPtr h.next function)
    (eq1 : x1 = encodePtr arguments) (live1 : OldPtr h.next arguments)
    (eq2 : x2 = encodePtr environment) (live2 : OldPtr h.next environment)
    (atoms : HeapAtoms 2147483647 h.heap) (envAtoms : PtrAtoms 2147483647 environment)
    (reads : Lisp.ReadAtoms 2147483647 events) :
    ∃ h' p, Lisp.Apply cfg h function arguments environment h' p events ∧ Lisp.Keeps h h' ∧
      BoundedResult st' h' result p := by
  obtain ⟨h', p, evaluated, matched', rootEq⟩ :=
    apply_refines cfg run h function arguments environment matched valid eq0 eq1 eq2 live0 live1 live2
  obtain ⟨valid', kept, live'⟩ := Lisp.apply_valid cfg evaluated valid live0 live1 live2
  have bounded := Lisp.apply_atoms cfg 2147483647 truth evaluated atoms envAtoms reads
  exact ⟨h', p, evaluated, kept,
    bounded_result matched' rootEq valid' live' bounded.1 bounded.2⟩

end SectorLisp.Word

#print axioms SectorLisp.Word.bounded_result
#print axioms SectorLisp.Word.eval_bounded
#print axioms SectorLisp.Word.evlis_bounded
#print axioms SectorLisp.Word.evcon_bounded
#print axioms SectorLisp.Word.apply_bounded
