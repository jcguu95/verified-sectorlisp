import SlispCompiler.Correctness.PrintSourceBudgetExtraction
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- The printer's actual DX may retain the original pointer or contain its
positive teletype echo. Both are represented source pointers; no unchanged
DX or successful execution is assumed. Aided by Muse Spark and Codex. -/
def FullImagePrintDxRep (next : Nat) (word : Word) : Prop :=
  ∃ pointer : Ptr, word=encodePtr pointer ∧ PtrInHeap next pointer

theorem fullImage_print_character_dx_rep (next : Nat) (registers : AssemblyPrinter.PrintRegisters) (byte : Byte) :
    FullImagePrintDxRep next (AssemblyPrinter.putCharacter registers byte).dx := by
  refine ⟨.atom (0x0e00+(if byte=BitVec.ofNat 8 13 then 10 else byte.toNat)),rfl,?_⟩
  change 0x0e00+(if byte=BitVec.ofNat 8 13 then 10 else byte.toNat)<32768
  have bounded := byte.isLt
  split <;> omega

theorem fullImage_print_name_dx_rep (next : Nat) (name : List Byte) (registers : AssemblyPrinter.PrintRegisters)
    (represented : FullImagePrintDxRep next registers.dx) :
    FullImagePrintDxRep next (AssemblyPrinter.nameRegisters name registers).dx := by
  induction name generalizing registers with
  | nil => exact represented
  | cons byte rest ih => exact ih _ (fullImage_print_character_dx_rep next registers byte)

macro "full_image_print_dx_branches" : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero represented
    exact fullImage_print_name_dx_rep _ name registers represented
  next =>
    intro address registers out requests reserve list listIH represented
    exact listIH represented
  next =>
    intro address head marker registers middle requests reserve fetched printed printedIH represented
    exact fullImage_print_character_dx_rep _ middle _
  next =>
    intro address head tailAddress marker registers middle out headRequests tailRequests headReserve tailReserve fetched printed tail printedIH tailIH represented
    exact tailIH (printedIH (fullImage_print_character_dx_rep _ registers marker))
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve fetched nonzero printed tail printedIH tailIH represented
    exact fullImage_print_character_dx_rep _ tailOut _
))

theorem fullImage_print_object_budget_dx_rep {context : AssemblyPrinter.PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {pointer : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List TeletypeRequest} {reserve next : Nat}
    (source : AssemblyPrinter.PrintObjectBudget context semantic names pointer registers out requests reserve)
    (represented : FullImagePrintDxRep next registers.dx) : FullImagePrintDxRep next out.dx := by
  refine AssemblyPrinter.PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => FullImagePrintDxRep next registers.dx → FullImagePrintDxRep next out.dx)
    (motive_2 := fun address marker registers out requests reserve _ => FullImagePrintDxRep next registers.dx → FullImagePrintDxRep next out.dx)
    ?_ ?_ ?_ ?_ ?_ source represented
  full_image_print_dx_branches

theorem fullImage_print_list_budget_dx_rep {context : AssemblyPrinter.PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List TeletypeRequest} {reserve next : Nat}
    (source : AssemblyPrinter.PrintListBudget context semantic names address marker registers out requests reserve)
    (represented : FullImagePrintDxRep next registers.dx) : FullImagePrintDxRep next out.dx := by
  refine AssemblyPrinter.PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => FullImagePrintDxRep next registers.dx → FullImagePrintDxRep next out.dx)
    (motive_2 := fun address marker registers out requests reserve _ => FullImagePrintDxRep next registers.dx → FullImagePrintDxRep next out.dx)
    ?_ ?_ ?_ ?_ ?_ source represented
  full_image_print_dx_branches
end SlispCompiler.Correctness
