import SectorLisp.AssemblyPrintBudget

namespace SectorLisp.AssemblyPrinter

open X86

/-- Inverting a finite atom annotation supplies its exact name, raw register
result, requests and eight-byte budget; it supplies no machine execution. -/
theorem print_atom_budget_shape {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {offset reserve : Nat} {registers out : PrintRegisters}
    {requests : List TeletypeRequest}
    (meaning : PrintObjectBudget context semantic names (.atom offset) registers out requests reserve) :
    ∃ name, names offset=some name ∧ (∀ byte ∈ name, byte ≠ 0) ∧ reserve=8 ∧
      out=nameRegisters name registers ∧ requests=nameRequests context name := by
  cases meaning with
  | atom lookup nonzero => exact ⟨_,lookup,nonzero,rfl,rfl,rfl⟩

end SectorLisp.AssemblyPrinter

#print axioms SectorLisp.AssemblyPrinter.print_atom_budget_shape
