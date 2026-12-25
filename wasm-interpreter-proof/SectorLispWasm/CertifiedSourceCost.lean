import SectorLispWasm.NamedEvaluationApplicationCollected
import SectorLispWasm.NamedEvaluationEvconCases
import SectorLispWasm.NamedEvaluationEvlis
import SectorLispWasm.NamedEvaluationAnonymous
import SectorLispWasm.NamedEvaluationResolve
import SectorLispWasm.NamedEvaluationConditional

namespace SectorLisp.WasmBridge
open SlispCompiler.Wasm

/-- SOURCE final heap and atom capacities. This has no actual machine state,
execution, callee correctness or induction hypothesis field. Its existence for
all intended original source nodes is a remaining source invariant duty. -/
structure SourceNodeResources (ceiling : EvaluationCeiling) (out : AssemblyLisp.EvalState)
    (after : SourceNames) : Prop where
  heap : out.data.next≤ceiling.heap
  atoms : after.finish≤ceiling.atoms

/-- SOURCE GC COMPATIBILITY and representation, distinct from resource bounds.
The original mixed-order cost is retained separately in the source constructor.
This certificate requires matching car-first identities, not an assumed actual
collector execution; the copied peak frontier is bounded exactly, without charging old subtrees.
Deriving certificates for the original scope remains open. -/
structure SourceGcCompatibility (ceiling : EvaluationCeiling) (mark : Nat)
    (st : AssemblyLisp.EvalState) (result : Ptr) (heap : Heap) (next : Nat) (root : Ptr) : Prop where
  collected : AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next result heap next root
  ordered : HeapOrdered st.data.heap
  markBound : mark≤st.data.next
  copy : ∃ v : Value, Represents st.data.heap result v ∧ st.data.next+(next-mark)≤ceiling.heap

/- These are the ALL18 original SOURCE cost shapes with explicit SOURCE resource,
encoding and GC compatibility certificates. No machine/run/child-correctness field.
Erasure/actual mutual simulation do NOT prove certificate existence, original
annotation completeness, arbitrary mixed-GC compatibility or initialization. -/
mutual
  inductive CertifiedEvalCost (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | nil (st environment names) (resources : SourceNodeResources ceiling st names) : CertifiedEvalCost metadata ceiling st (.atom 0) environment st (.atom 0) [] 1 names names
    | symbol {lookupCost : Nat} {st symbol environment result names} : symbol≠0 →
        AssocCost st.data.heap (.atom symbol) environment result lookupCost →
        Encodable (.atom symbol) →
        SourceNodeResources ceiling st names →
        CertifiedEvalCost metadata ceiling st (.atom symbol) environment st result [] (1+lookupCost) names names
    | quoted {st address arguments environment value rest names} :
        AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments) →
        AssemblyLisp.fetch st arguments=some (value,rest) →
        SourceNodeResources ceiling st names →
        CertifiedEvalCost metadata ceiling st (.cell address) environment st value [] 1 names names
    | conditional {childCost : Nat} {st out address clauses environment result events before after} :
        AssemblyLisp.fetch st (.cell address)=some (.atom 18,clauses) →
        CertifiedEvconCost metadata ceiling st clauses environment out result events childCost before after →
        SourceNodeResources ceiling out after →
        CertifiedEvalCost metadata ceiling st (.cell address) environment out result events (1+childCost) before after
    | application {firstCost gcCost secondCost : Nat} {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root before middle after} :
        AssemblyLisp.fetch st (.cell address)=some (function,arguments) → function≠.atom 12 → function≠.atom 18 →
        CertifiedEvlisCost metadata ceiling st arguments environment st1 values firstEvents firstCost before middle →
        CertifiedApplyCost metadata ceiling st1 function values environment st2 result secondEvents secondCost middle after →
        HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost →
        SourceGcCompatibility ceiling st.data.next st2 result heap next root →
        SourceNodeResources ceiling (AssemblyLisp.collect st2 heap next) after →
        CertifiedEvalCost metadata ceiling st (.cell address) environment (AssemblyLisp.collect st2 heap next) root
          (firstEvents++secondEvents) (1+firstCost+secondCost+gcCost) before after

  inductive CertifiedEvlisCost (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | nil (st environment names) (resources : SourceNodeResources ceiling st names) : CertifiedEvlisCost metadata ceiling st (.atom 0) environment st (.atom 0) [] 1 names names
    | cons {firstCost secondCost : Nat} {st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after} :
        arguments≠.atom 0 → AssemblyLisp.fetch st arguments=some (expression,savedTail) →
        CertifiedEvalCost metadata ceiling st expression environment st1 value ev1 firstCost before middle →
        CertifiedEvlisCost metadata ceiling st1 savedTail environment st2 values ev2 secondCost middle after →
        SourceNodeResources ceiling (AssemblyLisp.alloc st2 value values) after →
        CertifiedEvlisCost metadata ceiling st arguments environment (AssemblyLisp.alloc st2 value values)
          (.cell st2.data.next) (ev1++ev2) (2+firstCost+secondCost) before after

  inductive CertifiedEvconCost (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | selected {firstCost secondCost : Nat} {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after} :
        AssemblyLisp.fetch st clauses=some (clause,rest) → AssemblyLisp.fetch st clause=some (test,payload) →
        CertifiedEvalCost metadata ceiling st test environment st1 predicate ev1 firstCost before middle → predicate≠.atom 0 →
        AssemblyLisp.fetch st1 clauses=some (currentClause,currentRest) →
        AssemblyLisp.fetch st1 currentClause=some (ignored,bodyTail) → AssemblyLisp.fetch st1 bodyTail=some (body,bodyRest) →
        CertifiedEvalCost metadata ceiling st1 body environment st2 result ev2 secondCost middle after →
        SourceNodeResources ceiling st2 after →
        CertifiedEvconCost metadata ceiling st clauses environment st2 result (ev1++ev2) (1+firstCost+secondCost) before after
    | skipped {firstCost secondCost : Nat} {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after} :
        AssemblyLisp.fetch st clauses=some (clause,rest) → AssemblyLisp.fetch st clause=some (test,payload) →
        CertifiedEvalCost metadata ceiling st test environment st1 (.atom 0) ev1 firstCost before middle →
        AssemblyLisp.fetch st1 clauses=some (ignored,tail) →
        CertifiedEvconCost metadata ceiling st1 tail environment st2 result ev2 secondCost middle after →
        SourceNodeResources ceiling st2 after →
        CertifiedEvconCost metadata ceiling st clauses environment st2 result (ev1++ev2) (1+firstCost+secondCost) before after

  inductive CertifiedApplyCost (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling) :
      AssemblyLisp.EvalState → Ptr → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | anonymous {bindingCost childCost : Nat} {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events before after} :
        AssemblyLisp.fetch st (.cell address)=some (tag,functionTail) →
        AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail) →
        PairlisCost st.data parameters arguments environment st1 extended bindingCost →
        AssemblyLisp.fetch {st with data:=st1} functionTail=some (ignored,bodyTail) →
        AssemblyLisp.fetch {st with data:=st1} bodyTail=some (body,rest) →
        CertifiedEvalCost metadata ceiling {st with data:=st1} body extended st2 result events childCost before after →
        st1.next≤ceiling.heap → Encodable environment →
        SourceNodeResources ceiling st2 after →
        CertifiedApplyCost metadata ceiling st (.cell address) arguments environment st2 result events (1+bindingCost+childCost) before after
    | resolve {childCost lookupCost : Nat} {st out symbol arguments environment function result events before after} :
        AssemblyLisp.builtinKind symbol=.resolve → AssocCost st.data.heap (.atom symbol) environment function lookupCost →
        CertifiedApplyCost metadata ceiling st function arguments environment out result events childCost before after →
        Encodable (.atom symbol) →
        SourceNodeResources ceiling out after →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment out result events (1+lookupCost+childCost) before after
    | eq {st symbol arguments environment p tail q rest names} : AssemblyLisp.builtinKind symbol=.eq →
        AssemblyLisp.fetch st arguments=some (p,tail) → AssemblyLisp.fetch st tail=some (q,rest) →
        SourceNodeResources ceiling st names →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 1 names names
    | cons {st symbol arguments environment p tail q rest names} : AssemblyLisp.builtinKind symbol=.cons →
        AssemblyLisp.fetch st arguments=some (p,tail) → AssemblyLisp.fetch st tail=some (q,rest) →
        SourceNodeResources ceiling (AssemblyLisp.alloc st p q) names →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment (AssemblyLisp.alloc st p q) (.cell st.data.next) [] 2 names names
    | atom {st symbol arguments environment p rest names} : AssemblyLisp.builtinKind symbol=.atom →
        AssemblyLisp.fetch st arguments=some (p,rest) →
        SourceNodeResources ceiling st names →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 1 names names
    | car {st symbol arguments environment p rest x y names} : AssemblyLisp.builtinKind symbol=.car →
        AssemblyLisp.fetch st arguments=some (p,rest) → AssemblyLisp.fetch st p=some (x,y) →
        SourceNodeResources ceiling st names →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment st x [] 1 names names
    | cdr {st symbol arguments environment p rest x y names} : AssemblyLisp.builtinKind symbol=.cdr →
        AssemblyLisp.fetch st arguments=some (p,rest) → AssemblyLisp.fetch st p=some (x,y) →
        SourceNodeResources ceiling st names →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment st y [] 1 names names
    | read {primitiveCost : Nat} {st out symbol arguments environment p rest result events before after} :
        AssemblyLisp.builtinKind symbol=.read → AssemblyLisp.fetch st arguments=some (p,rest) →
        NamedReadCost metadata st arguments p environment out result events primitiveCost before after →
        SourceNodeResources ceiling out after →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment out result events (1+primitiveCost) before after
    | print {primitiveCost : Nat} {st out symbol arguments environment p rest result events before after} :
        AssemblyLisp.builtinKind symbol=.print → AssemblyLisp.fetch st arguments=some (p,rest) →
        NamedPrintCost metadata st arguments p environment out result events primitiveCost before after →
        st.data.next≤8192 →
        SourceNodeResources ceiling out after →
        CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment out result events (1+primitiveCost) before after
end


end SectorLisp.WasmBridge
