import SlispCompiler.Correctness.FullImageListReaderStateNilSourceReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
/- Opening ObjectStack is the same native8 body as ListStack. Reuse its
   ordinary return duty without rescanning or an extra CALL.
   Aided by Muse Spark and Codex. -/
theorem fullImage_object_list_ordinary_return_contract {image : Image}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (listContract : FullImageListOrdinaryReturnContract image source finalState value events budget) :
    FullImageObjectOrdinaryReturnContract image [40] source finalState value events budget := by
  intro auxiliary profiles haltProfile waitProfile before limit reserve target keyboardCursor environment pre keyboard covered pending
    found entry _token _destination _tokenEnd safe scratchRoom bufferRoom capacity room within fields platform quiet
  have found8 : lookupLabel image.labels 8=.ok target := by simpa using found
  exact listContract auxiliary profiles haltProfile waitProfile pre keyboard covered pending found8 entry safe
    scratchRoom bufferRoom capacity room within fields platform quiet

theorem fullCompile_object_opening_nil_ordinary_return_contract {text : String} {image : Image}
    {source : AssemblyReader.ReaderState} {result : TokenScanResult}
    (compiled : Full.compile text=.ok image)
    (observed : scanToken source.pending [] source.eval.world.keys=some result) (closing : result.token=[41]) :
    FullImageObjectOrdinaryReturnContract image [40] source (AssemblyReader.scanState fullImageReaderContext source result)
      (.atom 0) (AssemblyReader.scanEvents fullImageReaderContext source result) AssemblyReader.localStackAllowance :=
  fullImage_object_list_ordinary_return_contract (fullCompile_list_nil_ordinary_return_contract compiled observed closing)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_object_list_ordinary_return_contract
#print axioms SlispCompiler.Correctness.fullCompile_object_opening_nil_ordinary_return_contract
