import SectorLisp.X86.RuntimeEvalRep
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.X86.RuntimePureFrames
import SectorLisp.X86.RuntimePrintRep
import SectorLisp.X86.RuntimeGcRep

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Runtime representation with the inclusive zero-byte suffix needed by
the next READ. The upper limit is shared across recursive calls. Its zero
contents are an explicit initial RAM condition, not inferred from free space. -/
structure RuntimeSpareRep (semantic : RuntimeEvalState) (machine : State) (limit : Nat) : Prop where
  runtime : RuntimeEvalRep semantic machine
  spare : ReaderSpareBytes machine semantic.finish limit

theorem reader_spare_byte_frame {before out : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes before frontier limit)
    (segments : out.segments=before.segments)
    (frame : ∀ offset, frontier≤offset → offset≤limit →
      out.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset))=
        before.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset))) :
    ReaderSpareBytes out frontier limit := by
  refine ⟨spare.ordered,spare.bounded,?_⟩
  intro offset above below
  rw [segments]
  exact (frame offset above below).trans (spare.bytes offset above below)

theorem reader_spare_readonly_frame {before out : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes before frontier limit)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) :
    ReaderSpareBytes out frontier limit := by
  apply reader_spare_byte_frame spare segments
  intro offset above below
  rw [memory]

theorem runtime_spare_readonly_rep {semantic : RuntimeEvalState} {before out : State} {limit : Nat}
    (rep : RuntimeSpareRep semantic before limit) (evaluation : EvalMemoryRep semantic.eval out)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) :
    RuntimeSpareRep semantic out limit :=
  ⟨runtime_rep_readonly_frame rep.runtime evaluation memory segments,
    reader_spare_readonly_frame rep.spare memory segments⟩

/-- READ's already-derived output spare suffix combines with its updated
symbol scan. The pending byte stays in the reader state until the next outer
READ reconstructs it from the actual BP cache. -/
theorem runtime_spare_from_reader {reader : AssemblyReader.ReaderState} {machine : State}
    {world : BiosWorld} {limit : Nat} (rep : AssemblyReaderRep reader machine world)
    (spare : ReaderSpareBytes machine reader.finish limit) :
    RuntimeSpareRep (readerOutput reader) machine limit :=
  ⟨runtime_rep_from_reader rep,spare⟩

theorem runtime_cons_spare_rep {semantic : RuntimeEvalState} {before : State}
    {car cdr : Ptr} {limit : Nat} (rep : RuntimeSpareRep semantic before limit)
    (layout : ConsLayout before)
    (evaluation : EvalMemoryRep (AssemblyLisp.alloc semantic.eval car cdr) (cons6 before)) :
    RuntimeSpareRep (runtimeAlloc semantic car cdr) (cons6 before) limit :=
  ⟨runtime_cons_rep rep.runtime layout evaluation,cons_spare_bytes rep.spare layout⟩

/-- PRINT preserves every spare byte through the limit, including the
frontier byte. Bounding only the current frontier would not protect the
remaining zero region needed by a later longer READ. -/
theorem print_arguments_spare_bytes {context : PrintContext} {reserve frontier limit : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before out : State} {world after : BiosWorld}
    (spare : ReaderSpareBytes before frontier limit)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (ds : before.segments .ds=0x7c0)
    (floor : limit<(before.regs .sp).toNat-reserve) : ReaderSpareBytes out frontier limit := by
  apply reader_spare_byte_frame spare post.segments
  intro offset above below
  have bounded := spare.bounded
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩

theorem runtime_print_spare_rep {context : PrintContext} {semantic : RuntimeEvalState}
    {reserve limit : Nat} {registers : PrintRegisters} {requests : List TeletypeRequest}
    {before out : State} {world after : BiosWorld} (rep : RuntimeSpareRep semantic before limit)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (floor : limit<(before.regs .sp).toNat-reserve) :
    RuntimeSpareRep (runtimePrinted semantic requests) out limit := by
  have ordered := rep.spare.ordered
  exact ⟨runtime_print_return_rep rep.runtime post upper fields (by omega),
    print_arguments_spare_bytes rep.spare post rep.runtime.evaluation.heap.ds floor⟩

/-- CollectionOutside protects every byte at offsets through the common
limit when that inclusive interval lies below all recursive GC stack slots. -/
theorem gc_collection_spare_bytes {before out : State} {frontier limit mark finalNext depth : Nat}
    (spare : ReaderSpareBytes before frontier limit)
    (frame : ∀ point, CollectionOutside before mark finalNext depth point → out.memory point=before.memory point)
    (segments : out.segments=before.segments) (ds : before.segments .ds=0x7c0)
    (floor : limit+1≤(before.regs .sp).toNat-4*depth) : ReaderSpareBytes out frontier limit := by
  apply reader_spare_byte_frame spare segments
  intro offset above below
  have preservedByte := gc_collection_frame_symbol_byte frame segments ds floor (offset := offset) (by omega)
  simpa only [segments] using preservedByte

theorem runtime_collection_spare_rep {semantic : RuntimeEvalState} {before out : State}
    {heap : Heap} {next mark finalNext depth limit : Nat}
    (rep : RuntimeSpareRep semantic before limit)
    (evaluation : EvalMemoryRep (AssemblyLisp.collect semantic.eval heap next) out)
    (frame : ∀ point, CollectionOutside before mark finalNext depth point → out.memory point=before.memory point)
    (segments : out.segments=before.segments)
    (floor : limit+1≤(before.regs .sp).toNat-4*depth) :
    RuntimeSpareRep (runtimeCollect semantic heap next) out limit := by
  have ordered := rep.spare.ordered
  exact ⟨runtime_collection_rep rep.runtime evaluation frame segments (by omega),
    gc_collection_spare_bytes rep.spare frame segments rep.runtime.evaluation.heap.ds floor⟩

theorem runtime_gc_padding_spare_rep {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    (rep : RuntimeSpareRep semantic before limit) : RuntimeSpareRep semantic (evalGcPadding7 before) limit := by
  have frame := eval_gc_padding_frame before
  exact ⟨runtime_gc_padding_rep rep.runtime,reader_spare_readonly_frame rep.spare frame.memory frame.segments⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_spare_byte_frame
#print axioms SectorLisp.X86.reader_spare_readonly_frame
#print axioms SectorLisp.X86.runtime_spare_readonly_rep
#print axioms SectorLisp.X86.runtime_spare_from_reader
#print axioms SectorLisp.X86.runtime_cons_spare_rep
#print axioms SectorLisp.X86.print_arguments_spare_bytes
#print axioms SectorLisp.X86.runtime_print_spare_rep
#print axioms SectorLisp.X86.gc_collection_spare_bytes
#print axioms SectorLisp.X86.runtime_collection_spare_rep
#print axioms SectorLisp.X86.runtime_gc_padding_spare_rep
