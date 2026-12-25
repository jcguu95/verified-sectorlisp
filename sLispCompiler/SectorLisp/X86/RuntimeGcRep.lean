import SectorLisp.X86.RuntimeEvalRep
import SectorLisp.X86.GcCollection
import SectorLisp.X86.EvalGcTail

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The collection's actual byte footprint protects the entire ordered
symbol scan, including its frontier empty byte. The extra byte is explicit
in the stack separation, rather than inferred from the weaker name table. -/
theorem gc_collection_symbol_scan {before out : State} {start finish mark finalNext depth : Nat}
    {records : List (Nat × List Byte)} (scan : SymbolScanRep before start records finish)
    (frame : ∀ point, CollectionOutside before mark finalNext depth point → out.memory point=before.memory point)
    (segments : out.segments=before.segments) (ds : before.segments .ds=0x7c0)
    (floor : finish+1≤(before.regs .sp).toNat-4*depth) : SymbolScanRep out start records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  exact gc_collection_frame_symbol_byte frame segments ds floor (by omega)

/-- The seven actual post-Apply instructions retain the carried name table
while their existing memory proof derives the current evaluator state. -/
theorem runtime_gc_padding_rep {semantic : RuntimeEvalState} {before : State}
    (rep : RuntimeEvalRep semantic before) : RuntimeEvalRep semantic (evalGcPadding7 before) := by
  have frame := eval_gc_padding_frame before
  exact runtime_rep_readonly_frame rep (eval_gc_padding_eval_memory rep.evaluation) frame.memory frame.segments

/-- Combine an actual collection's derived evaluator memory and complete
byte footprint with the same carried records/frontier after compaction. -/
theorem runtime_collection_rep {semantic : RuntimeEvalState} {before out : State}
    {heap : Heap} {next mark finalNext depth : Nat} (rep : RuntimeEvalRep semantic before)
    (evaluation : EvalMemoryRep (AssemblyLisp.collect semantic.eval heap next) out)
    (frame : ∀ point, CollectionOutside before mark finalNext depth point → out.memory point=before.memory point)
    (segments : out.segments=before.segments)
    (floor : semantic.finish+1≤(before.regs .sp).toNat-4*depth) :
    RuntimeEvalRep (runtimeCollect semantic heap next) out :=
  ⟨evaluation,gc_collection_symbol_scan rep.symbols frame segments rep.evaluation.heap.ds floor⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_collection_symbol_scan
#print axioms SectorLisp.X86.runtime_gc_padding_rep
#print axioms SectorLisp.X86.runtime_collection_rep
