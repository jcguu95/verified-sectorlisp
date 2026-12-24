import SectorLispWasm.BindingCost
import SectorLispWasm.CollectorCost
import SectorLisp.AssemblyEval

namespace SectorLisp.WasmBridge

/-- Source-only finite costs for the two abstract primitive interfaces. Concrete READ
must carry compatible ordered names/frontier metadata; PRINT must carry its name map.
Neither relation contains a machine state, successful execution or post-state oracle. -/
structure PrimitiveCostRelations where
  read : AssemblyLisp.EvalState → Ptr → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat → Prop
  print : AssemblyLisp.EvalState → Ptr → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat → Prop

/-- These are ONLY source-interface refinement/completeness contracts. They must later
be supplied by concrete finite READ/PRINT specifications with coherent metadata. -/
structure PrimitiveCostSpec (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations) : Prop where
  readErase : ∀ {st arguments first environment out result events cost},
    primitive.read st arguments first environment out result events cost →
    effects.read st arguments first environment out result events
  printErase : ∀ {st arguments first environment out result events cost},
    primitive.print st arguments first environment out result events cost →
    effects.print st arguments first environment out result events
  readCost : ∀ {st arguments first environment out result events},
    effects.read st arguments first environment out result events →
    ∃ cost, primitive.read st arguments first environment out result events cost
  printCost : ∀ {st arguments first environment out result events},
    effects.print st arguments first environment out result events →
    ∃ cost, primitive.print st arguments first environment out result events cost

/- Shared source-only tick relations retain ALL18 original constructors, exact state,
result and ordered events. Evlis saves the old tail; Evcon and anonymous Apply refetch
from the current post-child state. Application retains the pre-Evlis GC mark and the
original collector order. No recursive machine run is a premise. -/
mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive EvalCost (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : EvalCost effects primitive st (.atom 0) environment st (.atom 0) [] 1
    | symbol {lookupCost : Nat} {st symbol environment result} : symbol ≠ 0 →
        AssocCost st.data.heap (.atom symbol) environment result lookupCost →
        EvalCost effects primitive st (.atom symbol) environment st result [] (1+lookupCost)
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st arguments = some (value,rest) →
        EvalCost effects primitive st (.cell address) environment st value [] 1
    | conditional {childCost : Nat} {st out address clauses environment result events} :
        AssemblyLisp.fetch st (.cell address) = some (.atom 18,clauses) →
        EvconCost effects primitive st clauses environment out result events childCost →
        EvalCost effects primitive st (.cell address) environment out result events (1+childCost)
    | application {firstCost gcCost secondCost : Nat} {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root} :
        AssemblyLisp.fetch st (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        EvlisCost effects primitive st arguments environment st1 values firstEvents firstCost →
        ApplyCost effects primitive st1 function values environment st2 result secondEvents secondCost →
        HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost →
        EvalCost effects primitive st (.cell address) environment (AssemblyLisp.collect st2 heap next) root
          (firstEvents++secondEvents) (1+firstCost+secondCost+gcCost)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive EvlisCost (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : EvlisCost effects primitive st (.atom 0) environment st (.atom 0) [] 1
    | cons {firstCost secondCost : Nat} {st st1 st2 arguments expression savedTail environment value values ev1 ev2} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st arguments = some (expression,savedTail) →
        EvalCost effects primitive st expression environment st1 value ev1 firstCost →
        EvlisCost effects primitive st1 savedTail environment st2 values ev2 secondCost →
        EvlisCost effects primitive st arguments environment (AssemblyLisp.alloc st2 value values)
          (.cell st2.data.next) (ev1++ev2) (2+firstCost+secondCost)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive EvconCost (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | selected {firstCost secondCost : Nat} {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2} :
        AssemblyLisp.fetch st clauses = some (clause,rest) → AssemblyLisp.fetch st clause = some (test,payload) →
        EvalCost effects primitive st test environment st1 predicate ev1 firstCost → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1 clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1 currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1 bodyTail = some (body,bodyRest) →
        EvalCost effects primitive st1 body environment st2 result ev2 secondCost →
        EvconCost effects primitive st clauses environment st2 result (ev1++ev2) (1+firstCost+secondCost)
    | skipped {firstCost secondCost : Nat} {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2} :
        AssemblyLisp.fetch st clauses = some (clause,rest) → AssemblyLisp.fetch st clause = some (test,payload) →
        EvalCost effects primitive st test environment st1 (.atom 0) ev1 firstCost →
        AssemblyLisp.fetch st1 clauses = some (ignored,tail) →
        EvconCost effects primitive st1 tail environment st2 result ev2 secondCost →
        EvconCost effects primitive st clauses environment st2 result (ev1++ev2) (1+firstCost+secondCost)

  inductive ApplyCost (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations) :
      AssemblyLisp.EvalState → Ptr → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | anonymous {bindingCost childCost : Nat} {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events} :
        AssemblyLisp.fetch st (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st functionTail = some (parameters,savedBodyTail) →
        PairlisCost st.data parameters arguments environment st1 extended bindingCost →
        AssemblyLisp.fetch {st with data := st1} functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch {st with data := st1} bodyTail = some (body,rest) →
        EvalCost effects primitive {st with data := st1} body extended st2 result events childCost →
        ApplyCost effects primitive st (.cell address) arguments environment st2 result events (1+bindingCost+childCost)
    | resolve {childCost lookupCost : Nat} {st out symbol arguments environment function result events} :
        AssemblyLisp.builtinKind symbol = .resolve → AssocCost st.data.heap (.atom symbol) environment function lookupCost →
        ApplyCost effects primitive st function arguments environment out result events childCost →
        ApplyCost effects primitive st (.atom symbol) arguments environment out result events (1+lookupCost+childCost)
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st arguments = some (p,tail) → AssemblyLisp.fetch st tail = some (q,rest) →
        ApplyCost effects primitive st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 1
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st arguments = some (p,tail) → AssemblyLisp.fetch st tail = some (q,rest) →
        ApplyCost effects primitive st (.atom symbol) arguments environment (AssemblyLisp.alloc st p q) (.cell st.data.next) [] 2
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st arguments = some (p,rest) →
        ApplyCost effects primitive st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 1
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st arguments = some (p,rest) → AssemblyLisp.fetch st p = some (x,y) →
        ApplyCost effects primitive st (.atom symbol) arguments environment st x [] 1
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st arguments = some (p,rest) → AssemblyLisp.fetch st p = some (x,y) →
        ApplyCost effects primitive st (.atom symbol) arguments environment st y [] 1
    | read {primitiveCost : Nat} {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st arguments = some (p,rest) →
        primitive.read st arguments p environment out result events primitiveCost →
        ApplyCost effects primitive st (.atom symbol) arguments environment out result events (1+primitiveCost)
    | print {primitiveCost : Nat} {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st arguments = some (p,rest) →
        primitive.print st arguments p environment out result events primitiveCost →
        ApplyCost effects primitive st (.atom symbol) arguments environment out result events (1+primitiveCost)
end

end SectorLisp.WasmBridge
