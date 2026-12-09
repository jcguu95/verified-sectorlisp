import SectorLisp.AssemblyRead
import SectorLisp.AssemblyPrint

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Extra semantic data required by the writable symbol table. The existing
evaluator state is preserved as a projection, so its heap/GC proofs remain
usable. Name records and frontier are threaded rather than recovered from
an unrelated state-indexed function. -/
structure RuntimeEvalState where
  eval : AssemblyLisp.EvalState
  records : List (Nat × List Byte)
  finish : Nat

def runtimeNames (st : RuntimeEvalState) : SymbolNames :=
  fun offset => lookupInitialOffset offset st.records

/-- Each outer READ180 executes MOV DX,BP. Therefore its initial lookahead
is the raw BP low byte, even when a previous Intern changed BP to name length.
Inner recursive reader pending bytes remain in the original ReaderState. -/
def readerInput (st : RuntimeEvalState) : AssemblyReader.ReaderState :=
  ⟨st.eval,st.records,st.finish,BitVec.ofNat 8 st.eval.cache.toNat⟩

def readerOutput (st : AssemblyReader.ReaderState) : RuntimeEvalState :=
  ⟨st.eval,st.records,st.finish⟩

def runtimeAlloc (st : RuntimeEvalState) (car cdr : Ptr) : RuntimeEvalState :=
  {st with eval := AssemblyLisp.alloc st.eval car cdr}

def runtimeCollect (st : RuntimeEvalState) (heap : Heap) (next : Nat) : RuntimeEvalState :=
  {st with eval := AssemblyLisp.collect st.eval heap next}

def runtimePairlis (st : RuntimeEvalState) (data : Lisp.State) : RuntimeEvalState :=
  {st with eval := {st.eval with data := data}}

def runtimePrinted (st : RuntimeEvalState) (requests : List TeletypeRequest) : RuntimeEvalState :=
  {st with eval := AssemblyPrinter.printedState st.eval requests}

/-- Concrete finite READ semantics with its actual unconditional argument
fetch. Output includes the new ordered records/frontier as well as evaluator
state. No CPU execution, stack resources or firmware result appears here. -/
inductive ReadEffect (context : AssemblyReader.ReaderContext) :
    RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List BiosEvent → Prop where
  | realized {st out arguments first rest environment result events} :
      AssemblyLisp.fetch st.eval arguments=some (first,rest) →
      AssemblyReader.Read context (readerInput st) out result events →
      ReadEffect context st arguments first environment (readerOutput out) result events

/-- Concrete finite PRINT semantics reads the current carried name table.
Its exact raw AX result and BIOS requests come from PrintBuiltin; metadata
stays unchanged while the resulting evaluator/world state is retained. -/
inductive PrintEffect (context : AssemblyPrinter.PrintContext) :
    RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List BiosEvent → Prop where
  | realized {st output arguments first environment result events} :
      AssemblyPrinter.PrintBuiltin context (runtimeNames st) st.eval
        arguments first environment output result events →
      PrintEffect context st arguments first environment {st with eval := output} result events

theorem runtime_alloc_projection (st : RuntimeEvalState) (car cdr : Ptr) :
    (runtimeAlloc st car cdr).eval=AssemblyLisp.alloc st.eval car cdr := rfl

theorem runtime_collect_projection (st : RuntimeEvalState) (heap : Heap) (next : Nat) :
    (runtimeCollect st heap next).eval=AssemblyLisp.collect st.eval heap next := rfl

theorem reader_input_cache (st : RuntimeEvalState) :
    (readerInput st).pending=BitVec.ofNat 8 (readerInput st).eval.cache.toNat := rfl

theorem print_effect_metadata {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : PrintEffect context st arguments first environment out result events) :
    out.records=st.records ∧ out.finish=st.finish := by
  cases effect
  exact ⟨rfl,rfl⟩

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.runtime_alloc_projection
#print axioms SectorLisp.AssemblyConcrete.runtime_collect_projection
#print axioms SectorLisp.AssemblyConcrete.reader_input_cache
#print axioms SectorLisp.AssemblyConcrete.print_effect_metadata
