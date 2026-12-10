import SectorLisp.AsmBinding
import SectorLisp.X86.BiosEnvironment

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- A typed assembly semantic state. Heap cells are the existing GC model;
atomic fields account for actual word reads at symbol/NIL offsets. The view
is partial: the final representation/domain theorem must establish the reads
it uses, rather than silently assigning Lisp fields to arbitrary RAM.

BP is a raw 16-bit cache word, not a permanent lookahead character invariant.
READ may change symbols and BP; BIOS effects may change BP during PRINT. -/
structure EvalState where
  data : Lisp.State
  atomicFields : Nat → Option Cell
  cache : X86.Word
  world : X86.BiosWorld

def fetch (st : EvalState) : Ptr → Option Cell
  | .atom symbol => st.atomicFields symbol
  | .cell address => st.data.heap address

def alloc (st : EvalState) (car cdr : Ptr) : EvalState :=
  {st with data := Lisp.alloc st.data car cdr}

def collect (st : EvalState) (heap : Heap) (next : Nat) : EvalState :=
  {st with data := ⟨heap,next⟩}

/-- These are pending primitive semantic interfaces, not verified BIOS or
reader/printer implementations. Their concrete definitions must come from
the fixed tokenization/interning/printing byte traces and chosen BIOS model
before an end-to-end theorem can use this evaluator.

PRINT receives the original argument marker and actual first word. Its raw
returned word must be represented by the result pointer in a successful typed
derivation; it is not forced to NIL. READ likewise includes its actual atomic
argument read. Events are processed keys/teletype requests, not assumed glyphs
or abstract readObject values. All BP/symbol/world changes remain explicit. -/
structure PrimitiveEffects where
  read : EvalState → Ptr → Ptr → Ptr → EvalState → Ptr → List X86.BiosEvent → Prop
  print : EvalState → Ptr → Ptr → Ptr → EvalState → Ptr → List X86.BiosEvent → Prop

/-- Assembly dispatch compares the whole AX against 50, then exact AL tags,
then intervals around CAR/CONS. Noncanonical low atoms have real interval
behavior; they are not assumed to be absent by this definition. -/
inductive BuiltinKind where
  | resolve | atom | print | read | car | cdr | cons | eq
  deriving DecidableEq, Repr

def builtinKind (symbol : Nat) : BuiltinKind :=
  if 50 < symbol then .resolve
  else if symbol=50 then .atom
  else if symbol=28 then .print
  else if symbol=23 then .read
  else if symbol=34 then .car
  else if symbol<42 then .cdr
  else if symbol=42 then .cons
  else .eq

def truth : Ptr := .atom 4

def eqResult (p q : Ptr) : Ptr := if p=q then truth else .atom 0

def atomResult : Ptr → Ptr
  | .atom _ => truth
  | .cell _ => .atom 0

mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive Eval (effects : PrimitiveEffects) :
      EvalState → Ptr → Ptr → EvalState → Ptr → List X86.BiosEvent → Prop where
    | nil (st environment) : Eval effects st (.atom 0) environment st (.atom 0) []
    | symbol {st symbol environment result} : symbol ≠ 0 →
        Assoc st.data.heap (.atom symbol) environment result →
        Eval effects st (.atom symbol) environment st result []
    | quoted {st address arguments environment value rest} :
        fetch st (.cell address) = some (.atom 12,arguments) →
        fetch st arguments = some (value,rest) →
        Eval effects st (.cell address) environment st value []
    | conditional {st out address clauses environment result events} :
        fetch st (.cell address) = some (.atom 18,clauses) →
        Evcon effects st clauses environment out result events →
        Eval effects st (.cell address) environment out result events
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root} :
        fetch st (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        Evlis effects st arguments environment st1 values firstEvents →
        Apply effects st1 function values environment st2 result secondEvents →
        C.HeapCollect st.data.next st2.data.heap st2.data.next result heap next root →
        Eval effects st (.cell address) environment (collect st2 heap next) root
          (firstEvents++secondEvents)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive Evlis (effects : PrimitiveEffects) :
      EvalState → Ptr → Ptr → EvalState → Ptr → List X86.BiosEvent → Prop where
    | nil (st environment) : Evlis effects st (.atom 0) environment st (.atom 0) []
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2} :
        arguments ≠ .atom 0 →
        fetch st arguments = some (expression,savedTail) →
        Eval effects st expression environment st1 value ev1 →
        Evlis effects st1 savedTail environment st2 values ev2 →
        Evlis effects st arguments environment (alloc st2 value values)
          (.cell st2.data.next) (ev1++ev2)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive Evcon (effects : PrimitiveEffects) :
      EvalState → Ptr → Ptr → EvalState → Ptr → List X86.BiosEvent → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2} :
        fetch st clauses = some (clause,rest) → fetch st clause = some (test,payload) →
        Eval effects st test environment st1 predicate ev1 → predicate ≠ .atom 0 →
        fetch st1 clauses = some (currentClause,currentRest) →
        fetch st1 currentClause = some (ignored,bodyTail) →
        fetch st1 bodyTail = some (body,bodyRest) →
        Eval effects st1 body environment st2 result ev2 →
        Evcon effects st clauses environment st2 result (ev1++ev2)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2} :
        fetch st clauses = some (clause,rest) → fetch st clause = some (test,payload) →
        Eval effects st test environment st1 (.atom 0) ev1 →
        fetch st1 clauses = some (ignored,tail) →
        Evcon effects st1 tail environment st2 result ev2 →
        Evcon effects st clauses environment st2 result (ev1++ev2)

  inductive Apply (effects : PrimitiveEffects) :
      EvalState → Ptr → Ptr → Ptr → EvalState → Ptr → List X86.BiosEvent → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events} :
        fetch st (.cell address) = some (tag,functionTail) →
        fetch st functionTail = some (parameters,savedBodyTail) →
        Pairlis st.data parameters arguments environment st1 extended →
        fetch {st with data := st1} functionTail = some (ignored,bodyTail) →
        fetch {st with data := st1} bodyTail = some (body,rest) →
        Eval effects {st with data := st1} body extended st2 result events →
        Apply effects st (.cell address) arguments environment st2 result events
    | resolve {st out symbol arguments environment function result events} :
        builtinKind symbol = .resolve → Assoc st.data.heap (.atom symbol) environment function →
        Apply effects st function arguments environment out result events →
        Apply effects st (.atom symbol) arguments environment out result events
    | eq {st symbol arguments environment p tail q rest} : builtinKind symbol = .eq →
        fetch st arguments = some (p,tail) → fetch st tail = some (q,rest) →
        Apply effects st (.atom symbol) arguments environment st (eqResult p q) []
    | cons {st symbol arguments environment p tail q rest} : builtinKind symbol = .cons →
        fetch st arguments = some (p,tail) → fetch st tail = some (q,rest) →
        Apply effects st (.atom symbol) arguments environment (alloc st p q) (.cell st.data.next) []
    | atom {st symbol arguments environment p rest} : builtinKind symbol = .atom →
        fetch st arguments = some (p,rest) →
        Apply effects st (.atom symbol) arguments environment st (atomResult p) []
    | car {st symbol arguments environment p rest x y} : builtinKind symbol = .car →
        fetch st arguments = some (p,rest) → fetch st p = some (x,y) →
        Apply effects st (.atom symbol) arguments environment st x []
    | cdr {st symbol arguments environment p rest x y} : builtinKind symbol = .cdr →
        fetch st arguments = some (p,rest) → fetch st p = some (x,y) →
        Apply effects st (.atom symbol) arguments environment st y []
    | read {st out symbol arguments environment p rest result events} :
        builtinKind symbol = .read → fetch st arguments = some (p,rest) →
        effects.read st arguments p environment out result events →
        Apply effects st (.atom symbol) arguments environment out result events
    | print {st out symbol arguments environment p rest result events} :
        builtinKind symbol = .print → fetch st arguments = some (p,rest) →
        effects.print st arguments p environment out result events →
        Apply effects st (.atom symbol) arguments environment out result events
end

theorem eval_nil_return (effects : PrimitiveEffects) (st : EvalState) (environment : Ptr) :
    Eval effects st (.atom 0) environment st (.atom 0) [] := .nil st environment

theorem eval_nil_exact {effects : PrimitiveEffects} {st out : EvalState}
    {environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st (.atom 0) environment out result events) :
    out = st ∧ result = .atom 0 ∧ events = [] := by
  cases run <;> simp_all

/-- All raw low atom offsets are dispatched, including the intervals that
contain QUOTE/COND/NIL when used as functions. -/
theorem builtin_dispatch_cases (symbol : Nat) :
    (builtinKind symbol = .resolve ↔ 50 < symbol) ∧
    (builtinKind symbol = .eq ↔ 42 < symbol ∧ symbol < 50) := by
  by_cases above : 50 < symbol
  · simp [builtinKind,above] <;> omega
  by_cases last : symbol=50
  · subst symbol; decide
  by_cases printing : symbol=28
  · subst symbol; decide
  by_cases reading : symbol=23
  · subst symbol; decide
  by_cases car : symbol=34
  · subst symbol; decide
  by_cases lower : symbol<42
  · simp [builtinKind,above,last,printing,reading,car,lower] <;> omega
  by_cases cons : symbol=42
  · subst symbol; decide
  simp [builtinKind,above,last,printing,reading,car,lower,cons] <;> omega

/-- The logical EQ is encoded identity. Its proof does not replace pointer
equality by equality of unfolded Lisp trees, which can change under copying. -/
theorem assembly_eq_c_encoding (p q : Ptr) :
    C.encodePtr (eqResult p q) = if C.encodePtr p = C.encodePtr q then (4 : Int) else 0 := by
  have sameResult : eqResult p q = Lisp.eqResult Lisp.cBuiltins p q := rfl
  rw [sameResult]
  exact Lisp.eqResult_word Lisp.cBuiltins p q

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.eval_nil_return
#print axioms SectorLisp.AssemblyLisp.eval_nil_exact
#print axioms SectorLisp.AssemblyLisp.builtin_dispatch_cases
#print axioms SectorLisp.AssemblyLisp.assembly_eq_c_encoding
