import SectorLispWasm.RepairedRawNamedSourceProperties
import SectorLisp.AssemblyConcretePrimitiveState
import SectorLispWasm.RepairedRawCopySourceBounds
import SectorLispWasm.RepairedPrintWordDecode

namespace SectorLisp.WasmBridge.RawConcrete
open AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- The existing concrete RuntimeEvalState and all18 original evaluator rules,
with the decoder-admitted raw READ boundary. Names/frontier travel through actual
source states. This is source semantics only; the existing WASM machine and
all raw named/certified relations are retained. Full intended raw alias/failure correspondence remains
open. Unlike an existential state-indexed metadata projection, this interface
cannot silently change the carried table between primitive calls. -/

/-- Exact finite executable source collection, with original compacted heap,
    root and frontier. No represented tree, global liveness or peak certificate
    is part of this source relation. The collector order is car-first. -/
def FiniteHeapCollect (mark : Nat) (heap : Heap) (base : Nat) (pointer : Ptr)
    (out : Heap) (next : Nat) (root : Ptr) : Prop :=
  ∃ fuel : Nat, ∃ result : CopyResult, copy heap mark fuel heap base pointer=some result ∧
    out=C.compactHeap result.heap mark base (result.next-base) ∧
    next=mark+(result.next-base) ∧ root=mapPtr (C.renumber mark base) result.root

/-- Finite executable source collection constructs its original logical cost.
    No cost, capacity certificate or machine execution is assumed. -/
theorem finite_heap_collect_cost_exists {mark base next : Nat} {heap out : Heap} {pointer root : Ptr}
    (source : FiniteHeapCollect mark heap base pointer out next root) :
    ∃ cost, HeapCollectCost mark heap base pointer out next root cost := by
  obtain ⟨fuel,result,copied,heapEq,nextEq,rootEq⟩:=source
  rw [heapEq,nextEq,rootEq]
  exact ⟨1+3*(result.next-base),.run (RepairedReader.raw_copy_source_ticks copied).2⟩

inductive ReadEffect (context : AssemblyReader.ReaderContext) :
    RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List BiosEvent → Prop where
  | realized {st out arguments first rest environment result events} :
      AssemblyLisp.fetch st.eval arguments=some (first,rest) →
      RepairedReader.ReadRawFields context (readerInput st) out result events →
      ReadEffect context st arguments first environment (readerOutput out) result events

/-- PRINT returns the typed interpretation of its actual raw AX word. All
original recursive printing, state, events and carried names are retained.
The original source relation still permits larger encoding aliases; this
interface decodes the word rather than returning an arbitrary alias. -/
inductive PrintEffect (context : AssemblyPrinter.PrintContext) :
    RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List BiosEvent → Prop where
  | realized {st output arguments first environment pointer events} :
      AssemblyPrinter.PrintBuiltin context (runtimeNames st) st.eval
        arguments first environment output pointer events →
      PrintEffect context st arguments first environment {st with eval:=output}
        (RepairedReader.decodePrintWord (encodePtr pointer)) events

/-- Every concrete source PRINT derives its canonical result width. No
result-fit premise or global heap window restriction is added. -/
theorem PrintEffect.word_fits {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent}
    (source : PrintEffect context st arguments first environment out result events) :
    RepairedReader.PrintResultFits result := by
  cases source
  exact RepairedReader.decode_print_word_fits _

mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive Eval (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Prop where
    | nil (st environment) : Eval readerContext printContext st (.atom 0) environment st (.atom 0) []
    | symbol {st symbol environment result} : symbol ≠ 0 →
        AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment result →
        Eval readerContext printContext st (.atom symbol) environment st result []
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st.eval arguments = some (value,rest) →
        Eval readerContext printContext st (.cell address) environment st value []
    | conditional {st out address clauses environment result events} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 18,clauses) →
        Evcon readerContext printContext st clauses environment out result events →
        Eval readerContext printContext st (.cell address) environment out result events
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root} :
        AssemblyLisp.fetch st.eval (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        Evlis readerContext printContext st arguments environment st1 values firstEvents →
        Apply readerContext printContext st1 function values environment st2 result secondEvents →
        FiniteHeapCollect st.eval.data.next st2.eval.data.heap st2.eval.data.next result heap next root →
        Eval readerContext printContext st (.cell address) environment (runtimeCollect st2 heap next) root
          (firstEvents++secondEvents)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive Evlis (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Prop where
    | nil (st environment) : Evlis readerContext printContext st (.atom 0) environment st (.atom 0) []
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st.eval arguments = some (expression,savedTail) →
        Eval readerContext printContext st expression environment st1 value ev1 →
        Evlis readerContext printContext st1 savedTail environment st2 values ev2 →
        Evlis readerContext printContext st arguments environment (runtimeAlloc st2 value values)
          (.cell st2.eval.data.next) (ev1++ev2)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive Evcon (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        Eval readerContext printContext st test environment st1 predicate ev1 → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1.eval clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1.eval currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1.eval bodyTail = some (body,bodyRest) →
        Eval readerContext printContext st1 body environment st2 result ev2 →
        Evcon readerContext printContext st clauses environment st2 result (ev1++ev2)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        Eval readerContext printContext st test environment st1 (.atom 0) ev1 →
        AssemblyLisp.fetch st1.eval clauses = some (ignored,tail) →
        Evcon readerContext printContext st1 tail environment st2 result ev2 →
        Evcon readerContext printContext st clauses environment st2 result (ev1++ev2)

  inductive Apply (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events} :
        AssemblyLisp.fetch st.eval (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st.eval functionTail = some (parameters,savedBodyTail) →
        AssemblyLisp.Pairlis st.eval.data parameters arguments environment st1 extended →
        AssemblyLisp.fetch (runtimePairlis st st1).eval functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch (runtimePairlis st st1).eval bodyTail = some (body,rest) →
        Eval readerContext printContext (runtimePairlis st st1) body extended st2 result events →
        Apply readerContext printContext st (.cell address) arguments environment st2 result events
    | resolve {st out symbol arguments environment function result events} :
        AssemblyLisp.builtinKind symbol = .resolve → AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment function →
        Apply readerContext printContext st function arguments environment out result events →
        Apply readerContext printContext st (.atom symbol) arguments environment out result events
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        Apply readerContext printContext st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) []
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        Apply readerContext printContext st (.atom symbol) arguments environment (runtimeAlloc st p q) (.cell st.eval.data.next) []
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        Apply readerContext printContext st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) []
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        Apply readerContext printContext st (.atom symbol) arguments environment st x []
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        Apply readerContext printContext st (.atom symbol) arguments environment st y []
    | read {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ReadEffect readerContext st arguments p environment out result events →
        Apply readerContext printContext st (.atom symbol) arguments environment out result events
    | print {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        PrintEffect printContext st arguments p environment out result events →
        Apply readerContext printContext st (.atom symbol) arguments environment out result events
end

end SectorLisp.WasmBridge.RawConcrete

#print axioms SectorLisp.WasmBridge.RawConcrete.PrintEffect.word_fits

#print axioms SectorLisp.WasmBridge.RawConcrete.finite_heap_collect_cost_exists
