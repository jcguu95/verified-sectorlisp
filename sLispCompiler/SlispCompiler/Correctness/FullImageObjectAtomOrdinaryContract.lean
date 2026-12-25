/- Every original nonopening atom constructor supplies ordinary caller return;
   ordered match/absence is chosen internally. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderAtomMatchedOrdinaryReturn
import SlispCompiler.Correctness.FullImageReaderAtomMissingOrdinaryReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_object_atom_ordinary_contract
    {text : String} {image : Image} {source : AssemblyReader.ReaderState}
    {token : List Byte} {budget : Nat}
    (compiled : Full.compile text=.ok image)
    (nonopening : token≠[40]) (nonempty : token≠[]) (localAllowance : 4≤budget) :
    FullImageObjectOrdinaryReturnContract image token source (AssemblyReader.internState source token)
      (.atom (SectorLisp.X86.internName token source.records source.finish).symbol) [] budget := by
  intro auxiliary profiles haltProfile waitProfile before limit reserve target keyboardCursor environment
    pre keyboard covered pending found entry represented destination tokenEnd _stack _scratch _buffer _capacity room within fields platform quiet
  have native : lookupLabel image.labels 12=.ok target := by simpa only [ite_eq_right nonopening] using found
  cases outcome : SectorLisp.X86.firstInitialName token source.records with
  | none =>
    have symbolRoom : source.finish+token.length+1≤image.layout.symbolLimit := by
      change (SectorLisp.X86.internName token source.records source.finish).finish≤image.layout.symbolLimit at room
      simpa only [SectorLisp.X86.intern_name_new outcome] using room
    have symbolWithin : source.finish+token.length+1≤limit := by
      change (SectorLisp.X86.internName token source.records source.finish).finish≤limit at within
      simpa only [SectorLisp.X86.intern_name_new outcome] using within
    have result := fullCompile_reader_atom_missing_ordinary_return auxiliary profiles haltProfile waitProfile
      compiled pre keyboard (by omega) pending native entry represented destination tokenEnd nonempty outcome symbolRoom symbolWithin fields platform quiet
    simpa only [SectorLisp.X86.intern_name_new outcome] using result
  | some symbol =>
    have result := fullCompile_reader_atom_matched_ordinary_return auxiliary profiles haltProfile waitProfile
      compiled pre keyboard (by omega) pending native entry represented destination tokenEnd outcome platform quiet
    simpa only [SectorLisp.X86.intern_name_existing outcome] using result
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_object_atom_ordinary_contract
