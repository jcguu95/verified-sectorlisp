import SectorLisp.LispSemantics

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev State := Lisp.State

/-- The fixed assembly's lookup-found relation. There is no empty-environment
stop rule: a finite derivation specifies an actually present matching binding.
The machine's behavior on absent bindings remains a separate domain issue. -/
inductive Assoc (h : Heap) (key : Ptr) : Ptr → Ptr → Prop where
  | hit {environment binding tail value} :
      Lisp.fetch h environment = some (binding,tail) →
      Lisp.fetch h binding = some (key,value) →
      Assoc h key environment value
  | miss {environment binding tail other value result} :
      Lisp.fetch h environment = some (binding,tail) →
      Lisp.fetch h binding = some (other,value) → key ≠ other →
      Assoc h key tail result → Assoc h key environment result

/-- Pairlis follows the assembly's loop: allocate the current binding, prepend
it to the environment, then process the remaining parameters and arguments.
Its allocations are operations, rather than assumed invariant conclusions. -/
inductive Pairlis : State → Ptr → Ptr → Ptr → State → Ptr → Prop where
  | nil (st arguments environment) :
      Pairlis st (.atom 0) arguments environment st environment
  | binding {st st' parameters arguments environment p ps q qs result} :
      Lisp.fetch st.heap parameters = some (p,ps) →
      Lisp.fetch st.heap arguments = some (q,qs) →
      Pairlis (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment)
        ps qs (.cell (st.next+1)) st' result →
      Pairlis st parameters arguments environment st' result

private theorem fetch_old_frame {src dst : Heap} {mark : Nat} {p : Ptr}
    (agree : OldAgree src dst mark) (old : OldPtr mark p) :
    Lisp.fetch dst p = Lisp.fetch src p := by
  cases p with
  | atom symbol => rfl
  | cell a => exact agree a old

private theorem fetch_old_children {h : Heap} {mark : Nat} {p car cdr : Ptr}
    (closed : OldClosed h mark) (old : OldPtr mark p)
    (cell : Lisp.fetch h p = some (car,cdr)) :
    OldPtr mark car ∧ OldPtr mark cdr := by
  cases p with
  | atom symbol => cases cell
  | cell a => exact closed a car cdr old cell

/-- A retained environment's actual association result survives collection.
The proof uses exact old-cell agreement, so it preserves pointer identity and
duplicate-binding precedence as well as unfolded environment values. -/
theorem assoc_old_transport {src dst : Heap} {mark : Nat} {key environment result : Ptr}
    (run : Assoc src key environment result)
    (closed : OldClosed src mark) (agree : OldAgree src dst mark)
    (old : OldPtr mark environment) : Assoc dst key environment result := by
  induction run with
  | hit environmentCell bindingCell =>
    have children := fetch_old_children closed old environmentCell
    exact .hit ((fetch_old_frame agree old).trans environmentCell)
      ((fetch_old_frame agree children.1).trans bindingCell)
  | miss environmentCell bindingCell different tail ih =>
    have children := fetch_old_children closed old environmentCell
    exact .miss ((fetch_old_frame agree old).trans environmentCell)
      ((fetch_old_frame agree children.1).trans bindingCell) different (ih children.2)

private theorem alloc_old {st : State} {p q : Ptr} {a : Nat}
    (old : a < st.next) : (Lisp.alloc st p q).heap a = st.heap a := by
  simp only [Lisp.alloc,write,if_neg (Nat.ne_of_lt old)]

/-- The iterative binding operations preserve every original allocated cell.
This logical frame is later connected to the real Cons byte-store frames. -/
theorem pairlis_old_frame {st out : State} {parameters arguments environment result : Ptr}
    (run : Pairlis st parameters arguments environment out result) :
    st.next ≤ out.next ∧ OldAgree st.heap out.heap st.next := by
  induction run with
  | nil st arguments environment => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | @binding st st' parameters arguments environment p ps q qs result hp hq tail ih =>
    constructor
    · have lower : st.next+2 ≤ st'.next := ih.1
      omega
    · intro a old
      have oldInner : a < (Lisp.alloc st p q).next := by
        change a < st.next+1
        omega
      have oldOuter : a < (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment).next := by
        change a < st.next+2
        omega
      exact (ih.2 a oldOuter).trans ((alloc_old oldInner).trans (alloc_old old))

/-- A concrete two-parameter input keeps duplicate keys distinct from their
values, so the binding precedence can be observed by the lookup relation. -/
def duplicateState (key first second : Nat) : State :=
  ⟨fun a => match a with
    | 0 => some (.atom key,.cell 1)
    | 1 => some (.atom key,.atom 0)
    | 2 => some (.atom first,.cell 3)
    | 3 => some (.atom second,.atom 0)
    | _ => none,4⟩

def duplicateFinal (key first second : Nat) : State :=
  let st := duplicateState key first second
  let firstBinding := Lisp.alloc st (.atom key) (.atom first)
  let firstEnvironment := Lisp.alloc firstBinding (.cell 4) (.atom 0)
  let secondBinding := Lisp.alloc firstEnvironment (.atom key) (.atom second)
  Lisp.alloc secondBinding (.cell 6) (.cell 5)

/-- Unlike the C profile's recursive binding order, the fixed assembly's
iterative profile gives the last duplicate parameter the lookup precedence.
This is a logical profile theorem, not yet an instruction trace. -/
theorem pairlis_duplicate_last (key first second : Nat) :
    Pairlis (duplicateState key first second) (.cell 0) (.cell 2) (.atom 0)
      (duplicateFinal key first second) (.cell 7) ∧
    Assoc (duplicateFinal key first second).heap (.atom key) (.cell 7) (.atom second) := by
  constructor
  · exact .binding (p := .atom key) (ps := .cell 1) (q := .atom first) (qs := .cell 3)
      rfl rfl (.binding (p := .atom key) (ps := .atom 0) (q := .atom second) (qs := .atom 0)
        rfl rfl (.nil _ _ _))
  · exact .hit (binding := .cell 6) (tail := .cell 5) rfl rfl

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.pairlis_old_frame
#print axioms SectorLisp.AssemblyLisp.pairlis_duplicate_last
#print axioms SectorLisp.AssemblyLisp.assoc_old_transport
