import SlispCompiler.Correctness.FullImagePrintProperKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintObjectConsKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintConsKeyboardRefinement
import SlispCompiler.Correctness.FullImagePrintDottedKeyboardRefinement

/- Complete mutual finite source-budget induction; every implementation IH is discharged.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_print_object_keyboard_body_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {sourceReserve limit : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List SectorLisp.X86.TeletypeRequest} {environment : InterruptLifecycle.Environment Memory}
    {pointer : Ptr} (compiled : Full.compile text=.ok image)
    (meaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      pointer registers out requests sourceReserve) :
    FullImagePrintObjectKeyboardRefinement image semantic pointer registers out requests sourceReserve limit
      environment profiles haltProfile waitProfile := by
  refine AssemblyPrinter.PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ =>
      FullImagePrintObjectKeyboardRefinement image semantic pointer registers out requests reserve limit environment profiles haltProfile waitProfile)
    (motive_2 := fun address marker registers out requests reserve _ =>
      FullImagePrintListKeyboardRefinement image semantic address marker registers out requests reserve limit environment profiles haltProfile waitProfile)
    ?_ ?_ ?_ ?_ ?_ meaning
  · intro offset name registers found nonzero
    exact fullCompile_print_atom_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled
      (AssemblyPrinter.PrintObjectBudget.atom found nonzero)
  · intro address registers out requests reserve list listIH
    exact fullCompile_print_object_cons_keyboard_refinement profiles haltProfile waitProfile compiled list listIH
  · intro address head marker registers middle headRequests headReserve fetched printed printedIH
    exact fullCompile_print_proper_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched printedIH
  · intro address head tailAddress marker registers middle out headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH
    exact fullCompile_print_cons_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched printedIH remainderIH
  · intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonzero printed remainder printedIH remainderIH
    exact fullCompile_print_dotted_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched nonzero printedIH remainder

theorem fullCompile_print_list_keyboard_body_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {sourceReserve limit : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List SectorLisp.X86.TeletypeRequest} {environment : InterruptLifecycle.Environment Memory}
    {address : Nat} {marker : Byte} (compiled : Full.compile text=.ok image)
    (meaning : AssemblyPrinter.PrintListBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      address marker registers out requests sourceReserve) :
    FullImagePrintListKeyboardRefinement image semantic address marker registers out requests sourceReserve limit
      environment profiles haltProfile waitProfile := by
  refine AssemblyPrinter.PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ =>
      FullImagePrintObjectKeyboardRefinement image semantic pointer registers out requests reserve limit environment profiles haltProfile waitProfile)
    (motive_2 := fun address marker registers out requests reserve _ =>
      FullImagePrintListKeyboardRefinement image semantic address marker registers out requests reserve limit environment profiles haltProfile waitProfile)
    ?_ ?_ ?_ ?_ ?_ meaning
  · intro offset name registers found nonzero
    exact fullCompile_print_atom_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled
      (AssemblyPrinter.PrintObjectBudget.atom found nonzero)
  · intro address registers out requests reserve list listIH
    exact fullCompile_print_object_cons_keyboard_refinement profiles haltProfile waitProfile compiled list listIH
  · intro address head marker registers middle headRequests headReserve fetched printed printedIH
    exact fullCompile_print_proper_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched printedIH
  · intro address head tailAddress marker registers middle out headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH
    exact fullCompile_print_cons_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched printedIH remainderIH
  · intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonzero printed remainder printedIH remainderIH
    exact fullCompile_print_dotted_keyboard_refinement auxiliary testAuxiliary profiles haltProfile waitProfile compiled fetched nonzero printedIH remainder
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_object_keyboard_body_refinement
#print axioms SlispCompiler.Correctness.fullCompile_print_list_keyboard_body_refinement
