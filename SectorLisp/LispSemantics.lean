import SectorLisp.LogicalGc
import SectorLisp.GcBoundaryExample

namespace SectorLisp.Lisp

structure State where
  heap : Heap
  next : Nat

structure Builtins where
  truth : Nat
  quoteTag : Nat
  condTag : Nat
  readTag : Nat
  printTag : Nat
  atomTag : Nat
  carTag : Nat
  cdrTag : Nat
  consTag : Nat
  eqTag : Nat
  resolveAbove : Nat

/-- The pinned C symbol offsets. The 8086 profile must be checked separately. -/
def cBuiltins : Builtins := ⟨4, 6, 12, 17, 22, 28, 33, 37, 41, 46, 46⟩

def fetch (h : Heap) : Ptr → Option Cell
  | .atom _ => none
  | .cell a => h a

def alloc (st : State) (p q : Ptr) : State :=
  ⟨write st.heap st.next (p, q), st.next + 1⟩

def eqResult (cfg : Builtins) (p q : Ptr) : Ptr :=
  if p = q then .atom cfg.truth else .atom 0

def atomResult (cfg : Builtins) : Ptr → Ptr
  | .atom _ => .atom cfg.truth
  | .cell _ => .atom 0

/-- Language I/O observations. Character tokenization, interning, rendering and
BIOS traces must refine these events; no such implementation theorem is assumed. -/
inductive IoEvent where
  | readObject : Value → IoEvent
  | printObject : Value → IoEvent
  | newline : IoEvent
  deriving DecidableEq, Repr

mutual
  inductive ReadableValue : Value → Prop where
    | atom (s) : ReadableValue (.atom s)
    | cons {x y} : ReadableValue x → ReadableList y → ReadableValue (.cons x y)
  inductive ReadableList : Value → Prop where
    | nil : ReadableList (.atom 0)
    | cons {x y} : ReadableValue x → ReadableList y → ReadableList (.cons x y)
end

/-- Reader allocation has no forwarding or sharing construction. -/
inductive BuildTree : State → Value → State → Ptr → Prop where
  | atom (st s) : BuildTree st (.atom s) st (.atom s)
  | cons {st st1 st2 x y p q} : BuildTree st x st1 p → BuildTree st1 y st2 q →
      BuildTree st (.cons x y) (alloc st2 p q) (.cell st2.next)

/-- Association uses pointer equality and the first matching binding. -/
inductive Assoc (h : Heap) (x : Ptr) : Ptr → Ptr → Prop where
  | nil : Assoc h x (.atom 0) (.atom 0)
  | hit {env binding tail value} : fetch h env = some (binding, tail) →
      fetch h binding = some (x, value) → Assoc h x env value
  | miss {env binding tail key value result} : fetch h env = some (binding, tail) →
      fetch h binding = some (key, value) → x ≠ key → Assoc h x tail result → Assoc h x env result

/-- Both C argument sequencing choices preserve parameter-list precedence.
The iterative 8086 binding order is a separate semantic-profile obligation. -/
inductive Pairlis : State → Ptr → Ptr → Ptr → State → Ptr → Prop where
  | nil (st args env) : Pairlis st (.atom 0) args env st env
  | bindingFirst {st st1 st2 params args env p ps q qs tail} :
      fetch st.heap params = some (p, ps) → fetch st.heap args = some (q, qs) →
      st1 = alloc st p q → Pairlis st1 ps qs env st2 tail →
      Pairlis st params args env (alloc st2 (.cell st.next) tail) (.cell st2.next)
  | tailFirst {st st1 params args env p ps q qs tail} :
      fetch st.heap params = some (p, ps) → fetch st.heap args = some (q, qs) →
      Pairlis st ps qs env st1 tail →
      Pairlis st params args env
        (alloc (alloc st1 p q) (.cell st1.next) tail) (.cell (st1.next + 1))

mutual
  /-- Heap-aware Lisp evaluation with explicit collection at the C return
  boundaries. Constructors contain operations, not their correctness results. -/
  inductive Eval (cfg : Builtins) : State → Ptr → Ptr → State → Ptr → List IoEvent → Prop where
    | symbol {st s env result} : Assoc st.heap (.atom s) env result →
        Eval cfg st (.atom s) env st result []
    | quoted {st e args env value rest} : fetch st.heap e = some (.atom cfg.quoteTag, args) →
        fetch st.heap args = some (value, rest) → Eval cfg st e env st value []
    | conditional {st st1 e args env value events h' next' root'} :
        fetch st.heap e = some (.atom cfg.condTag, args) →
        Evcon cfg st args env st1 value events →
        C.HeapCollect st.next st1.heap st1.next value h' next' root' →
        Eval cfg st e env ⟨h', next'⟩ root' events
    | application {st st1 st2 e fn args env values result ev1 ev2 h' next' root'} :
        fetch st.heap e = some (fn, args) → fn ≠ .atom cfg.quoteTag → fn ≠ .atom cfg.condTag →
        Evlis cfg st args env st1 values ev1 → Apply cfg st1 fn values env st2 result ev2 →
        C.HeapCollect st.next st2.heap st2.next result h' next' root' →
        Eval cfg st e env ⟨h', next'⟩ root' (ev1 ++ ev2)

  inductive Evlis (cfg : Builtins) : State → Ptr → Ptr → State → Ptr → List IoEvent → Prop where
    | nil (st env) : Evlis cfg st (.atom 0) env st (.atom 0) []
    | cons {st st1 st2 args e oldTail env value ignored tail values ev1 ev2} :
        fetch st.heap args = some (e, oldTail) → Eval cfg st e env st1 value ev1 →
        fetch st1.heap args = some (ignored, tail) → Evlis cfg st1 tail env st2 values ev2 →
        Evlis cfg st args env (alloc st2 value values) (.cell st2.next) (ev1 ++ ev2)

  inductive Evcon (cfg : Builtins) : State → Ptr → Ptr → State → Ptr → List IoEvent → Prop where
    | selected {st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest ignored
        result ev1 ev2} :
        fetch st.heap clauses = some (clause, rest) → fetch st.heap clause = some (test, payload) →
        Eval cfg st test env st1 predicate ev1 → predicate ≠ .atom 0 →
        fetch st1.heap clause = some (ignored, bodyTail) →
        fetch st1.heap bodyTail = some (body, bodyRest) → Eval cfg st1 body env st2 result ev2 →
        Evcon cfg st clauses env st2 result (ev1 ++ ev2)
    | skipped {st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2} :
        fetch st.heap clauses = some (clause, rest) → fetch st.heap clause = some (test, payload) →
        Eval cfg st test env st1 (.atom 0) ev1 → fetch st1.heap clauses = some (ignored, tail) →
        Evcon cfg st1 tail env st2 result ev2 → Evcon cfg st clauses env st2 result (ev1 ++ ev2)

  inductive Apply (cfg : Builtins) : State → Ptr → Ptr → Ptr → State → Ptr → List IoEvent → Prop where
    | anonymous {st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events} :
        fetch st.heap fn = some (tag, fnTail) → fetch st.heap fnTail = some (params, bodyTail) →
        fetch st.heap bodyTail = some (body, rest) → Pairlis st params args env st1 extended →
        Eval cfg st1 body extended st2 result events → Apply cfg st fn args env st2 result events
    | resolve {st st1 st2 s args env fn result ev1 ev2} : cfg.resolveAbove < s →
        Eval cfg st (.atom s) env st1 fn ev1 → Apply cfg st1 fn args env st2 result ev2 →
        Apply cfg st (.atom s) args env st2 result (ev1 ++ ev2)
    | eq {st args env p tail q rest} : fetch st.heap args = some (p, tail) →
        fetch st.heap tail = some (q, rest) →
        Apply cfg st (.atom cfg.eqTag) args env st (eqResult cfg p q) []
    | cons {st args env p tail q rest} : fetch st.heap args = some (p, tail) →
        fetch st.heap tail = some (q, rest) →
        Apply cfg st (.atom cfg.consTag) args env (alloc st p q) (.cell st.next) []
    | atom {st args env p rest} : fetch st.heap args = some (p, rest) →
        Apply cfg st (.atom cfg.atomTag) args env st (atomResult cfg p) []
    | car {st args env p rest x y} : fetch st.heap args = some (p, rest) →
        fetch st.heap p = some (x, y) → Apply cfg st (.atom cfg.carTag) args env st x []
    | cdr {st args env p rest x y} : fetch st.heap args = some (p, rest) →
        fetch st.heap p = some (x, y) → Apply cfg st (.atom cfg.cdrTag) args env st y []
    | readObject {st st1 args env value result} : ReadableValue value → BuildTree st value st1 result →
        Apply cfg st (.atom cfg.readTag) args env st1 result [.readObject value]
    | printObject {st args env p rest value} : fetch st.heap args = some (p, rest) →
        Represents st.heap p value →
        Apply cfg st (.atom cfg.printTag) args env st (.atom 0) [.printObject value]
    | printLine (st env) :
        Apply cfg st (.atom cfg.printTag) (.atom 0) env st (.atom 0) [.newline]
end

/-- This primitive observes encoded cons identity, including the sharing change
of GC, rather than equality of the trees stored at the two pointers. -/
theorem eqResult_word (cfg : Builtins) (p q : Ptr) :
    C.encodePtr (eqResult cfg p q) =
      if C.encodePtr p = C.encodePtr q then (cfg.truth : Int) else 0 := by
  by_cases same : p = q
  · subst q
    simp [eqResult, C.encodePtr]
  · have different : C.encodePtr p ≠ C.encodePtr q := by
      intro eq
      exact same (C.encodePtr_injective eq)
    rw [if_neg different]
    simp [eqResult, same, C.encodePtr]

/-- Source sharing yields T; the exact compacted heap yields NIL under the same
language EQ primitive, although the result still represents the same tree. -/
theorem gc_alias_eq_observation :
    Apply cBuiltins ⟨sharedHeap, 3⟩ (.atom 46) (.cell 2) (.atom 0)
      ⟨sharedHeap, 3⟩ (.atom 4) [] ∧
    ∃ h, HeapInvariant h 4 ∧ Represents h (.cell 3) sharedValue ∧
      Apply cBuiltins ⟨h, 4⟩ (.atom 46) (.cell 3) (.atom 0) ⟨h, 4⟩ (.atom 0) [] := by
  constructor
  · exact Apply.eq (p := .cell 0) (tail := .cell 1) (q := .cell 0) (rest := .atom 0) rfl rfl
  · obtain ⟨h, valid, layout, tree, root, tail⟩ := C.shared_boundary_state
    exact ⟨h, valid, tree, Apply.eq (p := .cell 0) (tail := .cell 2) (q := .cell 1)
      (rest := .atom 0) root tail⟩

end SectorLisp.Lisp

#print axioms SectorLisp.Lisp.eqResult_word
#print axioms SectorLisp.Lisp.gc_alias_eq_observation
