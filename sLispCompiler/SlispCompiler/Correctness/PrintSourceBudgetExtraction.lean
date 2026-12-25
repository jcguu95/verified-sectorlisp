import SlispCompiler.Correctness.FullImageApplyPrintSourceEntryBiosEvents

/- Extract the original nonempty source PRINT object budget and exact output.
Aided by Muse Spark and Codex. -/
namespace SectorLisp.AssemblyConcrete
open AssemblyPrinter X86
set_option autoImplicit false

theorem print_stack_fits_nonempty_budget
    {policy : StackPolicy} {context : PrintContext} {semantic output : RuntimeEvalState}
    {arguments first localEnvironment result : Ptr} {observations : List BiosEvent}
    (fits : PrintStackFits policy context semantic arguments first localEnvironment output result observations)
    (nonempty : arguments≠.atom 0) :
    ∃ registers requests reserve,
      PrintObjectBudget context semantic.eval (runtimeNames semantic) first
        ⟨BitVec.ofNat 16 28,encodePtr localEnvironment⟩ registers requests reserve ∧
      reserve≤policy.printReserve semantic arguments ∧
      output=runtimePrinted semantic requests ∧ observations=requests.map BiosEvent.teletype ∧
      registers.ax=encodePtr result ∧ PtrInHeap semantic.eval.data.next result := by
  obtain ⟨reserve,certificate,covered⟩ := fits
  cases certificate with
  | realized printed returned bounded =>
    cases printed with
    | empty object => exact False.elim (nonempty rfl)
    | nonempty nonzero object => exact ⟨_,_,reserve,object,covered,rfl,rfl,returned,bounded⟩
theorem print_stack_fits_empty_budget
    {policy : StackPolicy} {context : PrintContext} {semantic output : RuntimeEvalState}
    {arguments first localEnvironment result : Ptr} {observations : List BiosEvent}
    (fits : PrintStackFits policy context semantic arguments first localEnvironment output result observations)
    (empty : arguments=.atom 0) :
    ∃ registers requests reserve,
      PrintObjectBudget context semantic.eval (runtimeNames semantic) first
        (putCharacter ⟨BitVec.ofNat 16 28,encodePtr localEnvironment⟩ (BitVec.ofNat 8 13)) registers requests reserve ∧
      reserve≤policy.printReserve semantic arguments ∧
      output=runtimePrinted semantic (characterRequests context (BitVec.ofNat 8 13)++requests) ∧
      observations=(characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype ∧
      registers.ax=encodePtr result ∧ PtrInHeap semantic.eval.data.next result := by
  cases empty
  obtain ⟨reserve,certificate,covered⟩ := fits
  cases certificate with
  | realized printed returned bounded =>
    cases printed with
    | empty object => exact ⟨_,_,reserve,object,covered,rfl,rfl,returned,bounded⟩
    | nonempty nonzero object => exact False.elim (nonzero rfl)
end SectorLisp.AssemblyConcrete
#print axioms SectorLisp.AssemblyConcrete.print_stack_fits_nonempty_budget

#print axioms SectorLisp.AssemblyConcrete.print_stack_fits_empty_budget
