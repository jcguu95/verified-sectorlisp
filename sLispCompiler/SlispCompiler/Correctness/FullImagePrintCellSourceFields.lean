import SectorLisp.AssemblyConcretePrimitiveStack

/- Source cell fields follow from the finite printer budget, without a machine history.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp

theorem print_object_budget_cell_fetch
    {context : AssemblyPrinter.PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : X86.SymbolNames} {address reserve : Nat}
    {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest}
    (budget : AssemblyPrinter.PrintObjectBudget context semantic names (.cell address) registers out requests reserve) :
    ∃ head tail, AssemblyLisp.fetch semantic (.cell address)=some (head,tail) := by
  cases budget with
  | cons list =>
    cases list with
    | proper fetched printed => exact ⟨_,_,fetched⟩
    | cons fetched printed remainder => exact ⟨_,_,fetched⟩
    | dotted fetched nonzero printed remainder => exact ⟨_,_,fetched⟩

theorem print_stack_fits_cell_fetch
    {policy : AssemblyConcrete.StackPolicy} {context : AssemblyPrinter.PrintContext}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {address : Nat} {arguments environment result : Ptr}
    {events : List X86.BiosEvent}
    (fits : AssemblyConcrete.PrintStackFits policy context semantic arguments (.cell address) environment output result events) :
    ∃ head tail,AssemblyLisp.fetch semantic.eval (.cell address)=some (head,tail) := by
  obtain ⟨reserve,certificate,covered⟩ := fits
  cases certificate with
  | realized printed resultWord resultBound =>
    cases printed with
    | empty object => exact print_object_budget_cell_fetch object
    | nonempty nonzero object => exact print_object_budget_cell_fetch object

end SlispCompiler.Correctness
