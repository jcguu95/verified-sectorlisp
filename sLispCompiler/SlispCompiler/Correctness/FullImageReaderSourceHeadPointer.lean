import SlispCompiler.Correctness.FullImageReaderOrdinaryReturnContract
import SectorLisp.X86.InternSearchRepresentation
import SectorLisp.AssemblyReadStack
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 500000
set_option maxRecDepth 16384
/- Original reader head pointer bounds follow source semantics and the original
   represented namespace, independently of child machine execution.
   Aided by Muse Spark and Codex. -/
private theorem reader_source_intern_symbol_bound {image : Image} {source : AssemblyReader.ReaderState}
    {before : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image (readerOutput source) before limit reserve) (token : List Byte) :
    (internName token source.records source.finish).symbol<32768 := by
  have scan := pre.representation.runtime.symbols
  cases found : firstInitialName token source.records with
  | none => rw [intern_name_new found];exact scan.bounded
  | some symbol =>
    have member := first_initial_name_member found
    have bound := (symbol_scan_record_bounds scan.chain member).2
    rw [intern_name_existing found]
    have finish := scan.bounded
    change symbol<32768
    omega

private theorem reader_source_list_output_pointer {context : AssemblyReader.ReaderContext}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent}
    (run : AssemblyReader.ReadList context source finalState value events) :
    PtrInHeap finalState.eval.data.next value := by
  cases run with
  | nil observed closing => change (0 : Nat)<32768;decide
  | cons observed nonclosing headRun tailRun => change _<_+1;omega

/-- Every original source ObjectStack head is a legitimate allocation pointer;
there is no AX-result or successful child-execution premise. -/
theorem fullImage_reader_source_head_pointer {image : Image} {source headState : AssemblyReader.ReaderState}
    {before : State} {limit reserve : Nat} {result : TokenScanResult} {head : Ptr}
    {headEvents : List BiosEvent} {headBudget : Nat}
    (pre : FullImageExecutionPre image (readerOutput source) before limit reserve)
    (sourceHead : AssemblyReader.ObjectStack fullImageReaderContext result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget) :
    PtrInHeap headState.eval.data.next head := by
  have semantic := AssemblyReader.object_stack_semantics sourceHead
  generalize tokenEq : result.token=token at semantic
  cases semantic with
  | atom different nonempty =>
    change (internName token source.records source.finish).symbol<32768
    exact reader_source_intern_symbol_bound pre token
  | list sourceList => exact reader_source_list_output_pointer sourceList
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_reader_source_head_pointer
