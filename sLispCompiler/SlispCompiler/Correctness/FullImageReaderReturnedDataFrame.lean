/- Returned-boundary data preservation from actual semantic representation:
   this stronger API admits terminal SP32768 and requires no new call word.
   The original retained-data source is preserved unchanged; its old module
   is not rebuilt or imported. Pure footprint is an explicit compiler/source
   invariant, not a future machine endpoint oracle.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReturnedExecutionResources
import SlispCompiler.Correctness.FullImageFreshTripleRead
import SlispCompiler.Correctness.FullImageReadSourceRetainedState
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144
/-- A contiguous name chain covers every byte strictly before its frontier,
including the internal NULs. Its writable terminal byte is excluded. -/
theorem returned_reader_symbol_prefix_coverage {start finish point : Nat} {records : List (Nat × List Byte)}
    (chain : initialSymbolChain start records finish=true)
    (lower : start≤point) (upper : point<finish) :
    ∃ offset name i, (offset,name)∈records ∧ i≤name.length ∧ point=offset+i := by
  induction records generalizing start with
  | nil =>
    have same : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using chain
    omega
  | cons entry rest ih =>
    rcases entry with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using chain
    by_cases here : point<start+name.length+1
    · refine ⟨offset,name,point-start,List.mem_cons_self,?_,?_⟩ <;> omega
    · obtain ⟨later,bytes,i,member,bound,equal⟩ := ih parsed.2 (by omega)
      exact ⟨later,bytes,i,List.mem_cons_of_mem _ member,bound,equal⟩

/-- Two representations of a retained source name determine the same RAM
bytes. No execution or byte-preservation premise is supplied. -/
theorem returned_reader_retained_namespace {before out : State} {source finalState : RuntimeEvalState}
    (initial : RuntimeEvalRep source before) (finalRep : RuntimeEvalRep finalState out)
    (records : ∃ added,finalState.records=source.records++added) :
    ∀ point : Nat,point<source.finish →
      out.memory (physical (out.segments .ds) (BitVec.ofNat 16 point))=
        before.memory (physical (before.segments .ds) (BitVec.ofNat 16 point)) := by
  intro point upper
  obtain ⟨offset,name,i,member,bound,equal⟩ :=
    returned_reader_symbol_prefix_coverage initial.symbols.chain (Nat.zero_le _) upper
  obtain ⟨added,append⟩ := records
  have retained : (offset,name)∈finalState.records := by
    rw [append];exact List.mem_append_left _ member
  have first := (initial.symbols.names offset name member).1
  have last := (finalRep.symbols.names offset name retained).1
  rw [equal]
  by_cases inside : i<name.length
  · exact (last.bytes i inside).trans (first.bytes i inside).symm
  · have atEnd : i=name.length := by omega
    rw [atEnd]
    exact last.terminator.trans first.terminator.symm

/-- Original allocated cells have identical two field words at the represented
endpoint, because the source reader retains the old heap. -/
theorem returned_reader_retained_heap_words {before out : State} {source finalState : RuntimeEvalState}
    (initial : RuntimeEvalRep source before) (finalRep : RuntimeEvalRep finalState out)
    (heap : OldAgree source.eval.data.heap finalState.eval.data.heap source.eval.data.next)
    {address : Nat} {car cdr : Ptr} (cell : source.eval.data.heap address=some (car,cdr)) :
    loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) ∧
      loadWord out .ds (encodeCell address+2)=loadWord before .ds (encodeCell address+2) := by
  have old := initial.evaluation.heap.domain address car cdr cell
  have retained : finalState.eval.data.heap address=some (car,cdr) := (heap address old).trans cell
  have first := initial.evaluation.heap.encoded address car cdr cell
  have last := finalRep.evaluation.heap.encoded address car cdr retained
  exact ⟨last.1.trans first.1.symm,last.2.trans first.2.symm⟩

/-- A pure classification of the original compiler data footprint. Deriving
this from the initial compiler/source invariant is a separate obligation;
it is neither a future machine result nor a byte-frame oracle. -/
def FullImageReaderRetainedDataFootprint (image : Image) (source : RuntimeEvalState) : Prop :=
  ∀ offset byte,(offset,byte)∈image.dataBytes → offset<source.finish ∨
    ∃ word : Word,
      ((∃ address car cdr,source.eval.data.heap address=some (car,cdr) ∧
        (word=encodeCell address ∨ word=encodeCell address+2)) ∨ word=0xfffc ∨ word=0xfffe) ∧
      (physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)=
        physical (BitVec.ofNat 16 image.layout.segment) word ∨
       physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)=
        physical (BitVec.ofNat 16 image.layout.segment) word+1)

/-- Transport the entire original DataBytesLoaded predicate using source
retention and the two actual boundary words. The footprint is machine-free. -/
theorem reader_returned_retained_data {image : Image} {source finalState : RuntimeEvalState}
    {before out : State} {limit beforeReserve afterReserve : Nat}
    (initial : FullImageExecutionPre image source before limit beforeReserve)
    (finalPre : FullImageReturnedExecutionPre image finalState out limit afterReserve)
    (records : ∃ added,finalState.records=source.records++added)
    (heap : OldAgree source.eval.data.heap finalState.eval.data.heap source.eval.data.next)
    (boundary : loadWord out .ds 0xfffc=loadWord before .ds 0xfffc)
    (buffer : loadWord out .ds 0xfffe=loadWord before .ds 0xfffe)
    (footprint : FullImageReaderRetainedDataFootprint image source)
    (data : DataBytesLoaded image before) : DataBytesLoaded image out := by
  intro offset byte member
  rcases footprint offset byte member with names | ⟨word,kind,position⟩
  · have frame := returned_reader_retained_namespace initial.representation.runtime finalPre.representation.runtime records offset names
    rw [initial.dataSegment,finalPre.dataSegment] at frame
    exact frame.trans (data offset byte member)
  · have words : loadWord out .ds word=loadWord before .ds word := by
      rcases kind with ⟨address,car,cdr,cell,first | second⟩ | first | second
      · rw [first];exact (returned_reader_retained_heap_words initial.representation.runtime finalPre.representation.runtime heap cell).1
      · rw [second];exact (returned_reader_retained_heap_words initial.representation.runtime finalPre.representation.runtime heap cell).2
      · rw [first];exact boundary
      · rw [second];exact buffer
    rcases position with low | high
    · have frame := congrArg SectorLisp.Intel8086.BusAccess.lowByte words
      unfold loadWord at frame
      rw [initial.dataSegment,finalPre.dataSegment,fullImageRam_read16_lowByte,fullImageRam_read16_lowByte] at frame
      rw [low]
      exact frame.trans (by simpa only [low] using data offset byte member)
    · have frame := congrArg SectorLisp.Intel8086.BusAccess.highByte words
      unfold loadWord at frame
      rw [initial.dataSegment,finalPre.dataSegment,fullImageRam_read16_highByte,fullImageRam_read16_highByte] at frame
      rw [high]
      exact frame.trans (by simpa only [high] using data offset byte member)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.returned_reader_symbol_prefix_coverage
#print axioms SlispCompiler.Correctness.returned_reader_retained_namespace
#print axioms SlispCompiler.Correctness.returned_reader_retained_heap_words
#print axioms SlispCompiler.Correctness.reader_returned_retained_data
