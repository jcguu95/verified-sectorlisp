import SectorLisp.WordProcedures

namespace SectorLisp.Word
open C

theorem buildTree_refines {st st' : State} {v root}
    (run : BuildTree st v st' root) :
    ∀ h : Lisp.State, Matches st h → Lisp.Valid h →
      ∃ h' p, Lisp.BuildTree h v h' p ∧ Matches st' h' ∧ root = encodePtr p := by
  induction run with
  | atom st s =>
    intro h matched valid
    exact ⟨h, .atom s, .atom h s, matched, rfl⟩
  | @cons st st1 st2 x y p q hp hq ihp ihq =>
    intro h matched valid
    obtain ⟨h1, p', builtp, matched1, eqp⟩ := ihp h matched valid
    have valid1 := (Lisp.buildTree_valid builtp valid).1
    obtain ⟨h2, q', builtq, matched2, eqq⟩ := ihq h1 matched1 valid1
    have allocated := alloc_matches matched2 p' q'
    refine ⟨Lisp.alloc h2 p' q', .cell h2.next, .cons builtp builtq, ?_, allocated.2⟩
    rw [eqp, eqq]
    exact allocated.1

theorem assoc_refines {m : Memory} {x : Ptr} {env result : Int}
    (run : Assoc m (encodePtr x) env result) {h : Lisp.State}
    (layout : SourceLayout m h.heap) (valid : Lisp.Valid h) :
    ∀ environment : Ptr, env = encodePtr environment → OldPtr h.next environment →
      ∃ p, Lisp.Assoc h.heap x environment p ∧ result = encodePtr p := by
  induction run with
  | nil =>
    intro environment encoded live
    have nil : environment = .atom 0 := encode_zero.mp encoded.symm
    subst environment
    exact ⟨.atom 0, .nil, rfl⟩
  | @hit env binding tail value fields bindingFields =>
    intro environment encoded live
    rw [encoded] at fields
    obtain ⟨b, t, found, eqb, eqt, liveb, livet⟩ :=
      fields_decode (st := ⟨m, frontier h.next⟩) ⟨rfl, layout⟩ valid live fields
    rw [eqb] at bindingFields
    obtain ⟨key, value', bindingFound, eqkey, eqvalue, livekey, livevalue⟩ :=
      fields_decode (st := ⟨m, frontier h.next⟩) ⟨rfl, layout⟩ valid liveb bindingFields
    have keyEq : x = key := encodePtr_injective eqkey
    subst key
    exact ⟨value', .hit found bindingFound, eqvalue⟩
  | @miss env binding tail key value result fields bindingFields different recursive ih =>
    intro environment encoded live
    rw [encoded] at fields
    obtain ⟨b, t, found, eqb, eqt, liveb, livet⟩ :=
      fields_decode (st := ⟨m, frontier h.next⟩) ⟨rfl, layout⟩ valid live fields
    rw [eqb] at bindingFields
    obtain ⟨key', value', bindingFound, eqkey, eqvalue, livekey, livevalue⟩ :=
      fields_decode (st := ⟨m, frontier h.next⟩) ⟨rfl, layout⟩ valid liveb bindingFields
    have keyNe : x ≠ key' := by
      intro same
      apply different
      rw [same, eqkey]
    obtain ⟨p, lookup, eqp⟩ := ih t eqt livet
    exact ⟨p, .miss found bindingFound keyNe lookup, eqp⟩

theorem pairlis_refines {st st' : State} {params args env root : Int}
    (run : Pairlis st params args env st' root) :
    ∀ (h : Lisp.State) (parameters arguments environment : Ptr),
      Matches st h → Lisp.Valid h → params = encodePtr parameters →
      args = encodePtr arguments → env = encodePtr environment →
      OldPtr h.next parameters → OldPtr h.next arguments → OldPtr h.next environment →
      ∃ h' p, Lisp.Pairlis h parameters arguments environment h' p ∧
        Matches st' h' ∧ root = encodePtr p := by
  induction run with
  | nil st args env =>
    intro h parameters arguments environment matched valid eqp eqq eqenv livep liveq liveenv
    have nil : parameters = .atom 0 := encode_zero.mp eqp.symm
    subst parameters
    exact ⟨h, environment, .nil h arguments environment, matched, eqenv⟩
  | @bindingFirst st st1 st2 params args env p ps q qs tail fp fq allocated recursive ih =>
    intro h parameters arguments environment matched valid eqparams eqargs eqenv
      liveparams liveargs liveenv
    rw [eqparams] at fp
    rw [eqargs] at fq
    obtain ⟨p', ps', foundp, eqp, eqps, livep, liveps⟩ := fields_decode matched valid liveparams fp
    obtain ⟨q', qs', foundq, eqq, eqqs, liveq, liveqs⟩ := fields_decode matched valid liveargs fq
    subst st1
    have first := alloc_matches matched p' q'
    have kept := Lisp.alloc_keeps h p' q'
    have valid1 := Lisp.alloc_valid valid livep liveq
    have matched1 : Matches (alloc st p q) (Lisp.alloc h p' q') := by
      rw [eqp, eqq]; exact first.1
    obtain ⟨h2, tail', paired, matched2, eqtail⟩ :=
      ih (Lisp.alloc h p' q') ps' qs' environment matched1 valid1 eqps eqqs eqenv
        (oldPtr_mono kept.1 liveps) (oldPtr_mono kept.1 liveqs) (oldPtr_mono kept.1 liveenv)
    have last := alloc_matches matched2 (.cell h.next) tail'
    refine ⟨Lisp.alloc h2 (.cell h.next) tail', .cell h2.next,
      .bindingFirst foundp foundq rfl paired, ?_, last.2⟩
    rw [first.2, eqtail]
    exact last.1
  | @tailFirst st st1 params args env p ps q qs tail fp fq recursive ih =>
    intro h parameters arguments environment matched valid eqparams eqargs eqenv
      liveparams liveargs liveenv
    rw [eqparams] at fp
    rw [eqargs] at fq
    obtain ⟨p', ps', foundp, eqp, eqps, livep, liveps⟩ := fields_decode matched valid liveparams fp
    obtain ⟨q', qs', foundq, eqq, eqqs, liveq, liveqs⟩ := fields_decode matched valid liveargs fq
    obtain ⟨h1, tail', paired, matched1, eqtail⟩ :=
      ih h ps' qs' environment matched valid eqps eqqs eqenv liveps liveqs liveenv
    have first := alloc_matches matched1 p' q'
    have last := alloc_matches first.1 (.cell h1.next) tail'
    refine ⟨Lisp.alloc (Lisp.alloc h1 p' q') (.cell h1.next) tail', .cell (h1.next + 1),
      .tailFirst foundp foundq paired, ?_, ?_⟩
    · rw [eqp, eqq, first.2, eqtail]
      exact last.1
    · have cx : (alloc st1 (encodePtr p') (encodePtr q')).cx = st1.cx - 2 := rfl
      have root := last.2
      rw [cx] at root
      change st1.cx - 4 = encodePtr (.cell (h1.next + 1))
      change st1.cx - 2 - 2 = encodePtr (.cell (h1.next + 1)) at root
      omega

end SectorLisp.Word

#print axioms SectorLisp.Word.buildTree_refines
#print axioms SectorLisp.Word.assoc_refines
#print axioms SectorLisp.Word.pairlis_refines
