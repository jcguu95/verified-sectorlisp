import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.X86.RuntimeUniformIoBios
import SectorLisp.X86.RuntimeUniformApplicationBios

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Pure GC capacity/depth requirements for the particular semantic result.
They contain no machine SP or successful execution; shared entry room later
turns the selected local reserve into the actual stack/spare inequalities. -/
structure RuntimeGcLocalBounds (policy : StackPolicy) (semantic : RuntimeEvalState) (result : Ptr) : Prop where
  trees : ∀ tree, Represents semantic.eval.data.heap result tree →
    semantic.eval.data.next+tree.cells<8192 ∧ 4*(tree.depth+1)≤policy.gcReserve semantic result

/-- Pure additional READ bounds. Code/atomic-frontier conditions come from
RuntimeRecursiveInvariant, and actual RAM-zero/stack room remain separate. -/
structure RuntimeReadLocalBounds (input output : RuntimeEvalState) (limit : Nat) : Prop where
  heap : output.eval.data.next<8192
  within : output.finish≤limit
  scratch : 32768+4*output.eval.data.next+input.eval.world.keys.length+1<65536

/- Resource annotation of all18 finite concrete rules, using the fixed
binary's reader page0/color2 and printer page0/color2. Each recursive node
retains semantic premises and actual stack offsets. Only semantic leaf/GC
resource conditions are added; no machine outcome or child success is encoded.
Erasure and actual mutual machine correctness are subsequent obligations. -/
mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive RuntimeEvalBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : RuntimeEvalBudget policy limit st (.atom 0) environment st (.atom 0) [] 16
    | symbol {st symbol environment result} : symbol ≠ 0 →
        AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment result →
        RuntimeEvalBudget policy limit st (.atom symbol) environment st result [] 16
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st.eval arguments = some (value,rest) →
        RuntimeEvalBudget policy limit st (.cell address) environment st value [] 16
    | conditional {st out address clauses environment result events reserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 18,clauses) →
        RuntimeEvconBudget policy limit st clauses environment out result events reserve →
        RuntimeEvalBudget policy limit st (.cell address) environment out result events (max 16 reserve)
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root evlisReserve applyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        RuntimeEvlisBudget policy limit st arguments environment st1 values firstEvents evlisReserve →
        RuntimeApplyBudget policy limit st1 function values environment st2 result secondEvents applyReserve →
        AssemblyLisp.CarFirstHeapCollect st.eval.data.next st2.eval.data.heap st2.eval.data.next result heap next root →
        RuntimeGcLocalBounds policy st2 result →
        RuntimeEvalBudget policy limit st (.cell address) environment (runtimeCollect st2 heap next) root
          (firstEvents++secondEvents)
          (applicationStackReserve policy st2 result evlisReserve applyReserve)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive RuntimeEvlisBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : RuntimeEvlisBudget policy limit st (.atom 0) environment st (.atom 0) [] 16
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2 headReserve tailReserve} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st.eval arguments = some (expression,savedTail) →
        RuntimeEvalBudget policy limit st expression environment st1 value ev1 headReserve →
        RuntimeEvlisBudget policy limit st1 savedTail environment st2 values ev2 tailReserve →
        st2.eval.data.next+1<8192 →
        RuntimeEvlisBudget policy limit st arguments environment (runtimeAlloc st2 value values)
          (.cell st2.eval.data.next) (ev1++ev2) (evlisStackReserve headReserve tailReserve)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive RuntimeEvconBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        RuntimeEvalBudget policy limit st test environment st1 predicate ev1 predicateReserve → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1.eval clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1.eval currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1.eval bodyTail = some (body,bodyRest) →
        RuntimeEvalBudget policy limit st1 body environment st2 result ev2 bodyReserve →
        RuntimeEvconBudget policy limit st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        RuntimeEvalBudget policy limit st test environment st1 (.atom 0) ev1 predicateReserve →
        AssemblyLisp.fetch st1.eval clauses = some (ignored,tail) →
        RuntimeEvconBudget policy limit st1 tail environment st2 result ev2 bodyReserve →
        RuntimeEvconBudget policy limit st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)

  inductive RuntimeApplyBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events bodyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st.eval functionTail = some (parameters,savedBodyTail) →
        AssemblyLisp.Pairlis st.eval.data parameters arguments environment st1 extended →
        AssemblyLisp.fetch (runtimePairlis st st1).eval functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch (runtimePairlis st st1).eval bodyTail = some (body,rest) →
        RuntimeEvalBudget policy limit (runtimePairlis st st1) body extended st2 result events bodyReserve →
        st1.next<8192 →
        RuntimeApplyBudget policy limit st (.cell address) arguments environment st2 result events (max 16 bodyReserve)
    | resolve {st out symbol arguments environment function result events applyReserve} :
        AssemblyLisp.builtinKind symbol = .resolve → AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment function →
        RuntimeApplyBudget policy limit st function arguments environment out result events applyReserve →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment out result events (max 16 applyReserve)
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 16
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        st.eval.data.next+1<8192 →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment (runtimeAlloc st p q) (.cell st.eval.data.next) [] 16
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 16
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment st x [] 16
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment st y [] 16
    | read {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ReadStackFits policy readerMachineContext st arguments p environment out result events →
        RuntimeReadLocalBounds st out limit →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment out result events (max 16 (policy.readReserve st arguments))
    | print {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        PrintStackFits policy ⟨0,2⟩ st arguments p environment out result events →
        RuntimeApplyBudget policy limit st (.atom symbol) arguments environment out result events (max 16 (policy.printReserve st arguments))
end

/-- A semantic GC certificate and the common application room derive every
SP/spare condition used by the actual GC composition. Tree representation
is supplied by the semantic heap invariant, not a machine-output hypothesis. -/
theorem runtime_application_gc_bounds {policy : StackPolicy}
    {input current : RuntimeEvalState} {before : State} {limit evlisReserve applyReserve : Nat}
    {expression environment result : Ptr}
    (parent : RuntimeEvalEntry input before limit
      (applicationStackReserve policy current result evlisReserve applyReserve) expression environment)
    (bounds : RuntimeGcLocalBounds policy current result) :
    ∀ tree, Represents current.eval.data.heap result tree →
      516+4*(tree.depth+1)≤(before.regs .sp).toNat ∧ current.eval.data.next+tree.cells<8192 ∧
      limit+1+4+4*(tree.depth+1)≤(before.regs .sp).toNat := by
  intro tree represented
  have treeBounds := bounds.trees tree represented
  have covered := (application_stack_reserve_bounds policy current result evlisReserve applyReserve).2.2.2
  have lower := parent.room.lower
  have spare := parent.room.spare
  exact ⟨by omega,treeBounds.1,by omega⟩

/-- Initial recursive namespace facts and the semantic READ bounds construct
all extra reader requirements once the fitting finite certificate exposes its
finalReader. No successful machine output or memory representation is assumed. -/
theorem runtime_read_local_resources_of_bounds {input output : RuntimeEvalState}
    {finalReader : AssemblyReader.ReaderState} {limit : Nat}
    (invariant : RuntimeRecursiveInvariant input)
    (bounds : RuntimeReadLocalBounds input output limit)
    (outputEq : output=readerOutput finalReader) :
    RuntimeReaderLocalResources input finalReader limit := by
  subst output
  exact ⟨bounds.heap,bounds.within,invariant.codeLower,invariant.fieldsBefore,bounds.scratch⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_application_gc_bounds
#print axioms SectorLisp.X86.runtime_read_local_resources_of_bounds
