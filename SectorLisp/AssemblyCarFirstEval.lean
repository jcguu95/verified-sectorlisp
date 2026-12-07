import SectorLisp.AssemblyCarFirstGc

namespace SectorLisp.AssemblyLisp.CarFirst

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The existing fixed-assembly semantic rules with one explicit selection:
ordinary application uses the executable car-first collection profile. All
field reads, saved tails, primitive interfaces and exact I/O events are kept.
This is a semantic certificate; there are no machine or resource premises. -/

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
        CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result heap next root →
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

end SectorLisp.AssemblyLisp.CarFirst
