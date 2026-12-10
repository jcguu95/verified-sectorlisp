import SectorLisp.AssemblyConcretePrimitiveState
import SectorLisp.X86.AssemblyReaderRep
import SectorLisp.X86.ReadBuiltinEntryBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The full concrete evaluator representation keeps the ordered writable
symbol table alongside the existing heap/atomic/cache representation. Outer
READ derives its lookahead from BP, so pending/DX is not a global invariant. -/
structure RuntimeEvalRep (semantic : RuntimeEvalState) (machine : State) : Prop where
  evaluation : EvalMemoryRep semantic.eval machine
  symbols : SymbolScanRep machine 0 semantic.records semantic.finish

/-- A real reader return supplies the full concrete evaluator state for
the next call, including its newly interned records and final frontier. -/
theorem runtime_rep_from_reader {reader : AssemblyReader.ReaderState}
    {machine : State} {world : BiosWorld} (rep : AssemblyReaderRep reader machine world) :
    RuntimeEvalRep (readerOutput reader) machine := ⟨rep.evaluation,rep.symbols⟩

/-- Actual READ180 prepares DL from BP. The entry precondition uses the
carried table and existing memory representation, without asking that DX
already contain the lookahead before the MOV instruction. -/
theorem runtime_rep_read_input {semantic : RuntimeEvalState} {machine : State}
    (rep : RuntimeEvalRep semantic machine) : ReadBuiltinInputRep (readerInput semantic) machine :=
  ⟨rep.evaluation,rep.symbols,rfl⟩

/-- Byte/segment preservation transports the entire table, including its
empty frontier. Pure routine proofs provide these frames separately. -/
theorem runtime_rep_readonly_frame {semantic : RuntimeEvalState} {before out : State}
    (rep : RuntimeEvalRep semantic before) (evaluation : EvalMemoryRep semantic.eval out)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) :
    RuntimeEvalRep semantic out := by
  refine ⟨evaluation,?_⟩
  apply symbol_scan_frame rep.symbols
  intro offset bound
  rw [memory,segments]

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_rep_from_reader
#print axioms SectorLisp.X86.runtime_rep_read_input
#print axioms SectorLisp.X86.runtime_rep_readonly_frame
