import SectorLisp.X86.OriginalMainFirmwareKernelCheck

namespace SectorLisp.X86.OriginalInterpreter

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareKeyboardProtectedMemory
open FirmwareOriginalTransport FixedBinaryResourceCorrectnessCurrentDraft

/-- A description of the source evaluation, not a proof that it occurs.
    `EvaluationFitsResources` supplies its finite source derivation and bounds. -/
structure LispEvaluation where
  policy : StackPolicy -- Resource policy used by the existing theorem.
  limit : Nat -- Inclusive upper boundary of the spare symbol-name region.
  reserve : Nat -- Stack space reserved for this evaluation.
  input : RuntimeEvalState -- Initial Lisp heap, symbols and I/O world.
  output : RuntimeEvalState -- Expected final Lisp state and I/O world.
  expression : Ptr -- Lisp expression to evaluate.
  environment : Ptr -- Initial Lisp variable bindings.
  result : Ptr -- Expected result pointer in the final Lisp heap.
  events : List BiosEvent -- Expected ordered BIOS observations.

abbrev MachineState := State

/-- Finite source evaluation with the original allocation, GC and I/O bounds;
    this does not assume successful machine execution. -/
abbrev EvaluationFitsResources (evaluation : LispEvaluation) : Prop :=
  RuntimeEvalResourceBudget evaluation.policy evaluation.limit evaluation.input
    evaluation.expression evaluation.environment evaluation.output evaluation.result
    evaluation.events evaluation.reserve

/-- Exact Eval entry, loaded code, registers, RAM representation, zero spare
    bytes and stack separation, unchanged from the existing theorem. -/
abbrev MachineStartsAtEval (machine : MachineState) (evaluation : LispEvaluation) : Prop :=
  RuntimeEvalEntry evaluation.input machine evaluation.limit evaluation.reserve
    evaluation.expression evaluation.environment

/-- Valid heap and bounded atomic fields below the symbol frontier. -/
abbrev ValidLispData (input : RuntimeEvalState) : Prop :=
  RuntimeRecursiveInvariant input

/-- The existing loaded keyboard/queue and IRET-only PRINT profile.
    This is not a physical screen model. -/
abbrev CompatibleIO (machine : MachineState) (world : BiosWorld) : Prop :=
  OriginalCompatible machine world

/-- The witnesses produced by the existing machine-execution theorem. -/
structure EvalExecution where
  count : Nat -- Number of machine steps.
  final : State -- Final registers and memory.
  world : BiosWorld -- Final modeled I/O world.
  events : List BiosEvent -- Actual ordered BIOS observations.

/-- Loaded fixed code and the actual finite first-return execution, including
    the existing protected-memory and interrupt conditions. -/
def ExecutesEval (machine : MachineState) (evaluation : LispEvaluation)
    (execution : EvalExecution) : Prop :=
  FixedInterpreterCodeAtEntry machine ∧
  AdmittedBiosUntil SafePoint
    (fun st => (machine.regs .sp).toNat < (st.regs .sp).toNat)
    execution.count machine execution.final evaluation.input.eval.world
    execution.world execution.events ∧
  ArchitectureCore.Steps execution.count machine execution.final

/-- The original full procedure postcondition, including the returned pointer
    and its relationship to the expected semantic state. -/
abbrev ReturnsExpectedValue (machine : MachineState) (evaluation : LispEvaluation)
    (execution : EvalExecution) : Prop :=
  EvalProcedurePost evaluation.input.eval evaluation.output.eval machine
    execution.final evaluation.result

/-- Final RAM representation, modeled world and firmware compatibility. -/
def PreservesExpectedState (evaluation : LispEvaluation) (execution : EvalExecution) : Prop :=
  RuntimeSpareRep evaluation.output execution.final evaluation.limit ∧
  execution.world = evaluation.output.eval.world ∧
  OriginalCompatible execution.final execution.world

/-- Exact ordered observations, BIOS execution, and the original car-first
    source-evaluation conclusion; no physical display behavior is asserted. -/
def ProducesExpectedIO (machine : MachineState) (evaluation : LispEvaluation)
    (execution : EvalExecution) : Prop :=
  execution.events = evaluation.events ∧
  BiosExecution execution.count machine execution.final evaluation.input.eval.world
    execution.world execution.events ∧
  AssemblyLisp.CarFirst.Eval (projectedEffects readerMachineContext ⟨0,2⟩)
    evaluation.input.eval evaluation.expression evaluation.environment
    evaluation.output.eval evaluation.result execution.events

/-- The exact existing conclusion, retained here to check that the readable
    grouping neither drops a guarantee nor changes the execution witnesses. -/
def OriginalEvalContract (evaluation : LispEvaluation) (machine : MachineState) : Prop :=
  FixedInterpreterCodeAtEntry machine ∧
  ∃ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
    AdmittedBiosUntil SafePoint (fun st => (machine.regs .sp).toNat < (st.regs .sp).toNat)
      count machine actual evaluation.input.eval.world next actualEvents ∧
    EvalProcedurePost evaluation.input.eval evaluation.output.eval machine actual evaluation.result ∧
    RuntimeSpareRep evaluation.output actual evaluation.limit ∧
    actualEvents = evaluation.events ∧ next = evaluation.output.eval.world ∧
    ArchitectureCore.Steps count machine actual ∧
    BiosExecution count machine actual evaluation.input.eval.world next actualEvents ∧
    OriginalCompatible actual next ∧
    AssemblyLisp.CarFirst.Eval (projectedEffects readerMachineContext ⟨0,2⟩)
      evaluation.input.eval evaluation.expression evaluation.environment
      evaluation.output.eval evaluation.result actualEvents

/-- The readable conclusion is equivalent to the complete existing conclusion. -/
theorem clean_execution_iff_original_contract (evaluation : LispEvaluation) (machine : MachineState) :
    (∃ execution, ExecutesEval machine evaluation execution ∧
      ReturnsExpectedValue machine evaluation execution ∧
      PreservesExpectedState evaluation execution ∧
      ProducesExpectedIO machine evaluation execution) ↔ OriginalEvalContract evaluation machine := by
  constructor
  · rintro ⟨execution, ⟨code, run, steps⟩, post, ⟨spare, world, compatible⟩,
      ⟨events, bios, source⟩⟩
    exact ⟨code, execution.count, execution.final, execution.world, execution.events,
      run, post, spare, events, world, steps, bios, compatible, source⟩
  · rintro ⟨code, count, actual, next, actualEvents, run, post, spare, events,
      world, steps, bios, compatible, source⟩
    exact ⟨⟨count, actual, next, actualEvents⟩, ⟨code, run, steps⟩, post,
      ⟨spare, world, compatible⟩, ⟨events, bios, source⟩⟩

/-- The original Sector Lisp Eval procedure implements the specified finite
    Lisp evaluation under the existing four explicit contracts. -/
theorem original_interpreter_eval_correct
    (evaluation : LispEvaluation) -- Input, expected result/state and ordered I/O.
    (machine : MachineState) -- The 8086 machine state before Eval.
    (resources : EvaluationFitsResources evaluation) -- Finite source evaluation with stack, heap, GC and I/O bounds.
    (start : MachineStartsAtEval machine evaluation) -- Loaded code, Eval entry, registers and exact input RAM representation.
    (data : ValidLispData evaluation.input) -- Valid heap and bounded symbol fields.
    (io : CompatibleIO machine evaluation.input.eval.world) : -- Loaded keyboard handler/queue and IRET-only PRINT profile.
    ∃ execution, -- A finite execution with one common final state and event sequence.
      ExecutesEval machine evaluation execution ∧ -- Actual 8086 execution returns from Eval.
      ReturnsExpectedValue machine evaluation execution ∧ -- The returned pointer satisfies the original value/state postcondition.
      PreservesExpectedState evaluation execution ∧ -- Final RAM, I/O world and firmware compatibility match the contract.
      ProducesExpectedIO machine evaluation execution := by -- Ordered BIOS events match the car-first Lisp specification, not a physical screen.
  apply (clean_execution_iff_original_contract evaluation machine).mpr
  exact FixedBinaryConcreteFirmware.fixed_binary_eval_from_initial_state resources start data io

end SectorLisp.X86.OriginalInterpreter

#print axioms SectorLisp.X86.OriginalInterpreter.clean_execution_iff_original_contract
#print axioms SectorLisp.X86.OriginalInterpreter.original_interpreter_eval_correct
