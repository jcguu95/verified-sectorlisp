import SectorLisp.X86.PrintAtomObservedGoal
import SectorLisp.X86.PrintCellObserved
import SectorLisp.X86.PrintListNilObserved
import SectorLisp.X86.PrintListConsObserved
import SectorLisp.X86.PrintListDottedObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

macro "print_machine_observed_branches" environment:term : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero
    exact print_atom_observed_goal $environment lookup
  next =>
    intro address registers outRegisters requests reserve list listIH
    exact print_cell_observed_goal listIH
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
      before world resources entry source bounded readAl sameDx count out after events observed
    have minimum := print_object_budget_lower printed
    have result := print_list_nil_observed_first_return $environment resources fetched entry source readAl sameDx
      minimum (by omega) printedIH observed
    simpa only [properListRequests] using result
  next =>
    intro address head tailAddress marker registers middle outRegisters headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
      count out after events observed
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) tailReserve
    have tailBudget := Nat.le_max_right (headReserve+4) tailReserve
    have result := print_list_cons_observed_first_return $environment resources fetched entry source readAl sameDx
      minimum headBudget tailBudget printedIH remainderIH observed
    simpa only [consListRequests] using result
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonNil printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
      count out after events observed
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) (tailReserve+2)
    obtain ⟨name,lookup,nonzero,budgetEight,resultEq,requestsEq⟩ := print_atom_budget_shape remainder
    have result := print_list_dotted_observed_first_return $environment resources fetched entry source readAl sameDx
      lookup nonNil minimum headBudget printedIH observed
    simpa only [dottedTailRegisters,dottedListRequests,dottedTailRequests,resultEq,requestsEq,List.append_assoc] using result
))

/-- Universal actual object170 first-return preservation by mutual semantic
induction. The atom/cell/proper/cons/dotted branches discharge every backward
IH. Only independent firmware preservation, concrete code/heap/name/stack
resources and one observed run remain; no machine completion is assumed. -/
theorem print_object_machine_observed (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve) :
    PrintObjectObservedGoal context semantic names pointer registers outRegisters requests reserve := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => PrintObjectObservedGoal context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ => PrintListObservedGoal context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  print_machine_observed_branches environment

/-- Universal actual list124 first-return preservation. All five mutually
recursive semantic branches discharge their backward goals, transporting
the actual marker/DX, exact raw output, events and full caller/heap frames. -/
theorem print_list_machine_observed (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker registers outRegisters requests reserve) :
    PrintListObservedGoal context semantic names address marker registers outRegisters requests reserve := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => PrintObjectObservedGoal context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ => PrintListObservedGoal context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  print_machine_observed_branches environment

/-- Every finite unannotated object meaning admits a reserve and universal
actual first-return preservation. The proof annotates the semantic derivation
rather than assuming a successful child run or a chosen output endpoint. -/
theorem print_finite_object_machine_observed (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintObject context semantic names pointer registers outRegisters requests) :
    ∃ reserve, PrintObjectBudget context semantic names pointer registers outRegisters requests reserve ∧
      PrintObjectObservedGoal context semantic names pointer registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_object_has_budget meaning
  exact ⟨reserve,annotation,print_object_machine_observed environment annotation⟩

theorem print_finite_list_machine_observed (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintList context semantic names address marker registers outRegisters requests) :
    ∃ reserve, PrintListBudget context semantic names address marker registers outRegisters requests reserve ∧
      PrintListObservedGoal context semantic names address marker registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_list_has_budget meaning
  exact ⟨reserve,annotation,print_list_machine_observed environment annotation⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_object_machine_observed
#print axioms SectorLisp.X86.print_list_machine_observed
#print axioms SectorLisp.X86.print_finite_object_machine_observed
#print axioms SectorLisp.X86.print_finite_list_machine_observed
