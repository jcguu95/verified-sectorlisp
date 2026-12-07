import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Local reserves are supplied separately from the recursive bookkeeping.
Their adequacy for GC, READ and PRINT must be proved using the respective
machine contracts; no adequacy or machine execution is asserted by this type. -/
structure StackPolicy where
  gcReserve : RuntimeEvalState → Ptr → Nat
  readReserve : RuntimeEvalState → Ptr → Nat
  printReserve : RuntimeEvalState → Ptr → Nat

/-- Conservative reserve composition, relative to the parent's entry SP.
Sixteen bytes cover the nonrecursive prefixes; recursive CALL offsets are
the actual fixed-byte offsets. All values are byte counts. -/
def applicationStackReserve (policy : StackPolicy) (st : RuntimeEvalState)
    (result : Ptr) (evlisReserve applyReserve : Nat) : Nat :=
  max 16 (max (8+evlisReserve) (max (6+applyReserve) (4+policy.gcReserve st result)))

def evlisStackReserve (headReserve tailReserve : Nat) : Nat :=
  max 16 (max (4+headReserve) (4+tailReserve))

def evconStackReserve (predicateReserve bodyReserve : Nat) : Nat :=
  max 16 (max (4+predicateReserve) bodyReserve)

/-- A syntactic annotation of the finite concrete semantics. It preserves
all semantic premises and states, adds the real recursive entry offsets, and
records each local policy reserve. This alone is not a machine refinement. -/
mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive EvalStackBudget (policy : StackPolicy) (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : EvalStackBudget policy readerContext printContext st (.atom 0) environment st (.atom 0) [] 16
    | symbol {st symbol environment result} : symbol ≠ 0 →
        AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment result →
        EvalStackBudget policy readerContext printContext st (.atom symbol) environment st result [] 16
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st.eval arguments = some (value,rest) →
        EvalStackBudget policy readerContext printContext st (.cell address) environment st value [] 16
    | conditional {st out address clauses environment result events reserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 18,clauses) →
        EvconStackBudget policy readerContext printContext st clauses environment out result events reserve →
        EvalStackBudget policy readerContext printContext st (.cell address) environment out result events (max 16 reserve)
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root evlisReserve applyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        EvlisStackBudget policy readerContext printContext st arguments environment st1 values firstEvents evlisReserve →
        ApplyStackBudget policy readerContext printContext st1 function values environment st2 result secondEvents applyReserve →
        AssemblyLisp.CarFirstHeapCollect st.eval.data.next st2.eval.data.heap st2.eval.data.next result heap next root →
        EvalStackBudget policy readerContext printContext st (.cell address) environment (runtimeCollect st2 heap next) root
          (firstEvents++secondEvents)
          (applicationStackReserve policy st2 result evlisReserve applyReserve)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive EvlisStackBudget (policy : StackPolicy) (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : EvlisStackBudget policy readerContext printContext st (.atom 0) environment st (.atom 0) [] 16
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2 headReserve tailReserve} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st.eval arguments = some (expression,savedTail) →
        EvalStackBudget policy readerContext printContext st expression environment st1 value ev1 headReserve →
        EvlisStackBudget policy readerContext printContext st1 savedTail environment st2 values ev2 tailReserve →
        EvlisStackBudget policy readerContext printContext st arguments environment (runtimeAlloc st2 value values)
          (.cell st2.eval.data.next) (ev1++ev2) (evlisStackReserve headReserve tailReserve)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive EvconStackBudget (policy : StackPolicy) (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        EvalStackBudget policy readerContext printContext st test environment st1 predicate ev1 predicateReserve → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1.eval clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1.eval currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1.eval bodyTail = some (body,bodyRest) →
        EvalStackBudget policy readerContext printContext st1 body environment st2 result ev2 bodyReserve →
        EvconStackBudget policy readerContext printContext st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        EvalStackBudget policy readerContext printContext st test environment st1 (.atom 0) ev1 predicateReserve →
        AssemblyLisp.fetch st1.eval clauses = some (ignored,tail) →
        EvconStackBudget policy readerContext printContext st1 tail environment st2 result ev2 bodyReserve →
        EvconStackBudget policy readerContext printContext st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)

  inductive ApplyStackBudget (policy : StackPolicy) (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events bodyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st.eval functionTail = some (parameters,savedBodyTail) →
        AssemblyLisp.Pairlis st.eval.data parameters arguments environment st1 extended →
        AssemblyLisp.fetch (runtimePairlis st st1).eval functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch (runtimePairlis st st1).eval bodyTail = some (body,rest) →
        EvalStackBudget policy readerContext printContext (runtimePairlis st st1) body extended st2 result events bodyReserve →
        ApplyStackBudget policy readerContext printContext st (.cell address) arguments environment st2 result events (max 16 bodyReserve)
    | resolve {st out symbol arguments environment function result events applyReserve} :
        AssemblyLisp.builtinKind symbol = .resolve → AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment function →
        ApplyStackBudget policy readerContext printContext st function arguments environment out result events applyReserve →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment out result events (max 16 applyReserve)
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 16
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment (runtimeAlloc st p q) (.cell st.eval.data.next) [] 16
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 16
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment st x [] 16
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment st y [] 16
    | read {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ReadEffect readerContext st arguments p environment out result events →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment out result events (max 16 (policy.readReserve st arguments))
    | print {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        PrintEffect printContext st arguments p environment out result events →
        ApplyStackBudget policy readerContext printContext st (.atom symbol) arguments environment out result events (max 16 (policy.printReserve st arguments))
end

end SectorLisp.AssemblyConcrete
