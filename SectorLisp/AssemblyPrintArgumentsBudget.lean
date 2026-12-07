import SectorLisp.AssemblyPrintBudget

namespace SectorLisp.AssemblyPrinter

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Finite argument-printer semantics with the same object stack reserve.
The CR prefix needs eight bytes, already implied by every object budget. -/
inductive PrintArgumentsBudget (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) : Ptr → Ptr → PrintRegisters → PrintRegisters → List TeletypeRequest → Nat → Prop where
  | empty {first registers out requests reserve} :
      PrintObjectBudget context semantic names first
        (putCharacter registers (BitVec.ofNat 8 13)) out requests reserve →
      PrintArgumentsBudget context semantic names (.atom 0) first registers out
        (characterRequests context (BitVec.ofNat 8 13)++requests) reserve
  | nonempty {arguments first registers out requests reserve} : arguments ≠ .atom 0 →
      PrintObjectBudget context semantic names first registers out requests reserve →
      PrintArgumentsBudget context semantic names arguments first registers out requests reserve

theorem print_arguments_budget_erases {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {arguments first : Ptr} {registers out : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers out requests reserve) :
    PrintArguments context semantic names arguments first registers out requests := by
  cases meaning with
  | empty object => exact .empty (print_object_budget_erases object)
  | nonempty nonzero object => exact .nonempty nonzero (print_object_budget_erases object)

theorem print_arguments_has_budget {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {arguments first : Ptr} {registers out : PrintRegisters}
    {requests : List TeletypeRequest}
    (meaning : PrintArguments context semantic names arguments first registers out requests) :
    ∃ reserve, PrintArgumentsBudget context semantic names arguments first registers out requests reserve := by
  cases meaning with
  | empty object =>
    obtain ⟨reserve,budget⟩ := print_object_has_budget object
    exact ⟨reserve,.empty budget⟩
  | nonempty nonzero object =>
    obtain ⟨reserve,budget⟩ := print_object_has_budget object
    exact ⟨reserve,.nonempty nonzero budget⟩

theorem print_arguments_budget_lower {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {arguments first : Ptr} {registers out : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers out requests reserve) :
    8≤reserve := by
  cases meaning with
  | empty object => exact print_object_budget_lower object
  | nonempty _ object => exact print_object_budget_lower object

end SectorLisp.AssemblyPrinter

#print axioms SectorLisp.AssemblyPrinter.print_arguments_budget_erases
#print axioms SectorLisp.AssemblyPrinter.print_arguments_has_budget
#print axioms SectorLisp.AssemblyPrinter.print_arguments_budget_lower
