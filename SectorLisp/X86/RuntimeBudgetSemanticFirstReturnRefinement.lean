import SectorLisp.X86.RuntimeBudgetReaderClosedFirstReturnRefinement
import SectorLisp.X86.RuntimeBudgetErasure
import SectorLisp.AssemblyConcreteEvalProjection

namespace SectorLisp.X86

/-- Finite original-budget refinement at the represented routine entries.
The same policy, limit, reserve, evaluator states, pointers and ordered events
are retained. Reader and PRINT firmware are independent environment inputs;
all evaluator/reader machine IHs are discharged inside the imported recursors.
This does not assert boot initialization, a main-loop invariant, termination
for arbitrary input or physical-firmware correctness. Sources remain
uncompiled until the owner validates their current-first dependency closure. -/

/-- Original Eval resources yield both actual first-return goals and the
existing CarFirst semantics at the exact same result, state and events. -/
theorem runtime_eval_budget_semantic_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {expression environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalBudget policy limit input expression environment output result events reserve) :
    RuntimeEvalFirstReturnGoal input output limit reserve expression environment result events ∧
      RuntimeEvalObservedGoal input output limit reserve expression environment result events ∧
      AssemblyLisp.CarFirst.Eval (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval expression environment output.eval result events := by
  obtain ⟨firstReturn,observed⟩ :=
    runtime_eval_budget_reader_closed_first_return_refines readerFirmware printFirmware budget
  have semantic := AssemblyConcrete.eval_projects (runtime_eval_budget_semantics budget)
  exact ⟨firstReturn,observed,semantic⟩

/-- Original Evlis resources yield both actual first-return goals and the
existing CarFirst semantics at the exact same result, state and events. -/
theorem runtime_evlis_budget_semantic_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisBudget policy limit input arguments environment output result events reserve) :
    RuntimeEvlisFirstReturnGoal input output limit reserve arguments environment result events ∧
      RuntimeEvlisObservedGoal input output limit reserve arguments environment result events ∧
      AssemblyLisp.CarFirst.Evlis (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval arguments environment output.eval result events := by
  obtain ⟨firstReturn,observed⟩ :=
    runtime_evlis_budget_reader_closed_first_return_refines readerFirmware printFirmware budget
  have semantic := AssemblyConcrete.evlis_projects (runtime_evlis_budget_semantics budget)
  exact ⟨firstReturn,observed,semantic⟩

/-- Original Evcon resources yield both actual first-return goals and the
existing CarFirst semantics at the exact same result, state and events. -/
theorem runtime_evcon_budget_semantic_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {clauses environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconBudget policy limit input clauses environment output result events reserve) :
    RuntimeEvconFirstReturnGoal input output limit reserve clauses environment result events ∧
      RuntimeEvconObservedGoal input output limit reserve clauses environment result events ∧
      AssemblyLisp.CarFirst.Evcon (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval clauses environment output.eval result events := by
  obtain ⟨firstReturn,observed⟩ :=
    runtime_evcon_budget_reader_closed_first_return_refines readerFirmware printFirmware budget
  have semantic := AssemblyConcrete.evcon_projects (runtime_evcon_budget_semantics budget)
  exact ⟨firstReturn,observed,semantic⟩

/-- Original Apply resources yield both actual first-return goals and the
existing CarFirst semantics at the exact same result, state and events. -/
theorem runtime_apply_budget_semantic_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyBudget policy limit input function arguments environment output result events reserve) :
    RuntimeApplyFirstReturnGoal input output limit reserve function arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit reserve function arguments environment result events ∧
      AssemblyLisp.CarFirst.Apply (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval function arguments environment output.eval result events := by
  obtain ⟨firstReturn,observed⟩ :=
    runtime_apply_budget_reader_closed_first_return_refines readerFirmware printFirmware budget
  have semantic := AssemblyConcrete.apply_projects (runtime_apply_budget_semantics budget)
  exact ⟨firstReturn,observed,semantic⟩

/-- Every actual Eval strict first-return observation has the complete
machine post and spare representation, exact effects/world, and the CarFirst
semantic result labeled by those same actual events. Neither a selected
endpoint nor machine completion is supplied as a separate oracle. -/
theorem runtime_eval_budget_observed_semantic_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit reserve count : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {expression environment result : Ptr}
    {events actualEvents : List BiosEvent} {before actual : State} {next : BiosWorld}
    (budget : RuntimeEvalBudget policy limit input expression environment output result events reserve)
    (entry : RuntimeEvalEntry input before limit reserve expression environment)
    (invariant : RuntimeRecursiveInvariant input)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world next actualEvents) :
    EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧
      observeBiosEvents input.eval.world actualEvents=some next ∧
      AssemblyLisp.CarFirst.Eval (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval expression environment output.eval result actualEvents := by
  obtain ⟨firstReturn,observed,semantic⟩ :=
    runtime_eval_budget_semantic_first_return_refines readerFirmware printFirmware budget
  obtain ⟨post,spare,eventSame,worldSame,cpu,bios⟩ :=
    observed before entry invariant count actual next actualEvents original
  have actualSemantic : AssemblyLisp.CarFirst.Eval
      (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
      input.eval expression environment output.eval result actualEvents := by
    rw [eventSame]
    exact semantic
  exact ⟨post,spare,eventSame,worldSame,cpu,bios,bios_execution_observed bios,actualSemantic⟩

/-- Every actual Evlis strict first-return observation has the complete
machine post and spare representation, exact effects/world, and the CarFirst
semantic result labeled by those same actual events. Neither a selected
endpoint nor machine completion is supplied as a separate oracle. -/
theorem runtime_evlis_budget_observed_semantic_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit reserve count : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr}
    {events actualEvents : List BiosEvent} {before actual : State} {next : BiosWorld}
    (budget : RuntimeEvlisBudget policy limit input arguments environment output result events reserve)
    (entry : RuntimeEvlisEntry input before limit reserve arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world next actualEvents) :
    EvlisProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧
      observeBiosEvents input.eval.world actualEvents=some next ∧
      AssemblyLisp.CarFirst.Evlis (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval arguments environment output.eval result actualEvents := by
  obtain ⟨firstReturn,observed,semantic⟩ :=
    runtime_evlis_budget_semantic_first_return_refines readerFirmware printFirmware budget
  obtain ⟨post,spare,eventSame,worldSame,cpu,bios⟩ :=
    observed before entry invariant count actual next actualEvents original
  have actualSemantic : AssemblyLisp.CarFirst.Evlis
      (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
      input.eval arguments environment output.eval result actualEvents := by
    rw [eventSame]
    exact semantic
  exact ⟨post,spare,eventSame,worldSame,cpu,bios,bios_execution_observed bios,actualSemantic⟩

/-- Every actual Evcon strict first-return observation has the complete
machine post and spare representation, exact effects/world, and the CarFirst
semantic result labeled by those same actual events. Neither a selected
endpoint nor machine completion is supplied as a separate oracle. -/
theorem runtime_evcon_budget_observed_semantic_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit reserve count : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {clauses environment result : Ptr}
    {events actualEvents : List BiosEvent} {before actual : State} {next : BiosWorld}
    (budget : RuntimeEvconBudget policy limit input clauses environment output result events reserve)
    (entry : RuntimeEvconEntry input before limit reserve clauses environment)
    (invariant : RuntimeRecursiveInvariant input)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world next actualEvents) :
    EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧
      observeBiosEvents input.eval.world actualEvents=some next ∧
      AssemblyLisp.CarFirst.Evcon (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval clauses environment output.eval result actualEvents := by
  obtain ⟨firstReturn,observed,semantic⟩ :=
    runtime_evcon_budget_semantic_first_return_refines readerFirmware printFirmware budget
  obtain ⟨post,spare,eventSame,worldSame,cpu,bios⟩ :=
    observed before entry invariant count actual next actualEvents original
  have actualSemantic : AssemblyLisp.CarFirst.Evcon
      (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
      input.eval clauses environment output.eval result actualEvents := by
    rw [eventSame]
    exact semantic
  exact ⟨post,spare,eventSame,worldSame,cpu,bios,bios_execution_observed bios,actualSemantic⟩

/-- Every actual Apply strict first-return observation has the complete
machine post and spare representation, exact effects/world, and the CarFirst
semantic result labeled by those same actual events. Neither a selected
endpoint nor machine completion is supplied as a separate oracle. -/
theorem runtime_apply_budget_observed_semantic_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit reserve count : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {function arguments environment result : Ptr}
    {events actualEvents : List BiosEvent} {before actual : State} {next : BiosWorld}
    (budget : RuntimeApplyBudget policy limit input function arguments environment output result events reserve)
    (entry : RuntimeApplyEntry input before limit reserve function arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world next actualEvents) :
    ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧
      observeBiosEvents input.eval.world actualEvents=some next ∧
      AssemblyLisp.CarFirst.Apply (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval function arguments environment output.eval result actualEvents := by
  obtain ⟨firstReturn,observed,semantic⟩ :=
    runtime_apply_budget_semantic_first_return_refines readerFirmware printFirmware budget
  obtain ⟨post,spare,eventSame,worldSame,cpu,bios⟩ :=
    observed before entry invariant count actual next actualEvents original
  have actualSemantic : AssemblyLisp.CarFirst.Apply
      (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
      input.eval function arguments environment output.eval result actualEvents := by
    rw [eventSame]
    exact semantic
  exact ⟨post,spare,eventSame,worldSame,cpu,bios,bios_execution_observed bios,actualSemantic⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_budget_semantic_first_return_refines
#print axioms SectorLisp.X86.runtime_eval_budget_observed_semantic_refines
#print axioms SectorLisp.X86.runtime_evlis_budget_semantic_first_return_refines
#print axioms SectorLisp.X86.runtime_evlis_budget_observed_semantic_refines
#print axioms SectorLisp.X86.runtime_evcon_budget_semantic_first_return_refines
#print axioms SectorLisp.X86.runtime_evcon_budget_observed_semantic_refines
#print axioms SectorLisp.X86.runtime_apply_budget_semantic_first_return_refines
#print axioms SectorLisp.X86.runtime_apply_budget_observed_semantic_refines
