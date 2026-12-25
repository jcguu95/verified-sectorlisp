import SlispCompiler.Correctness.FullImageEventBiosCompleteValueContract

set_option autoImplicit false

namespace SlispCompiler.Correctness.ReadableCompiler
open SectorLisp SectorLisp.Intel8086

/-- Program, execution settings and resource parameters; no execution proof is stored here. -/
structure CompilerSetup where
  text : String -- Original Lisp source text.
  image : Image -- Claimed compiler output, checked by CompilationSucceeds.
  auxiliary : Bool -- Preserve the existing theorem's auxiliary setting.
  profiles : ExecutionData.Profiles -- Original instruction-execution profiles.
  haltProfile : InputControl.HaltTrapProfile -- Original HALT/trap profile.
  waitProfile : InputControl.WaitResumeProfile -- Original WAIT profile.
  environment : InterruptLifecycle.Environment Memory -- Original execution environment.
  world : X86.BiosWorld -- Initial keyboard and I/O world.
  policy : AssemblyConcrete.StackPolicy -- Source evaluation's resource policy.
  sourceReserve : Nat -- Original source stack reservation.
  spare : Nat -- Original extra stack reservation.

abbrev CompilationSucceeds (setup : CompilerSetup) : Prop :=
  Full.compile setup.text = .ok setup.image -- Explicit successful-compilation premise.

/-- Exactly the existing RAM and source/environment capacity conditions. -/
structure ValidCompilerEnvironment (setup : CompilerSetup) : Prop where
  ram : setup.environment.platform = OperandBus.ramPlatform -- Use the original RAM platform.
  keyCapacity : 512 + 2 * setup.world.keys.length ≤ 65534 -- Keyboard input fits its original region.
  stackFloor : 512 + (15904 + setup.sourceReserve + setup.spare + 2) ≤ 32768 -- Original stack/code separation.
  nameSuffix : 4096 + 1 + (15904 + setup.sourceReserve + setup.spare + 2) ≤ 32768 -- Original symbol-region/stack separation.

/-- Reconstruct the original domain without adding any source or machine outcome. -/
def originalDomain (setup : CompilerSetup) (valid : ValidCompilerEnvironment setup) :
    EventBiosSourceDomain setup.image setup.world :=
  ⟨setup.policy, setup.sourceReserve, setup.spare, valid.keyCapacity, valid.stackFloor, valid.nameSuffix⟩

structure CompilerSourceInput where
  datum : Datum -- Parsed source datum produced from the original text.
  state : AssemblyConcrete.RuntimeEvalState -- One common initial source state.

/-- Preparation includes every original decoding, relocation and initial-state guarantee. -/
def CorrectlyPrepared (setup : CompilerSetup) (input : CompilerSourceInput) : Prop :=
  ArchitectureDecodeStream (setup.image.code.map BitVec.toNat) ∧ -- Generated code decodes into 8086 instructions.
  NativeSourceApplicationRelocationProvenance setup.image ∧ -- Preserve exact native-application relocation provenance.
  CompilerTextDatum setup.text Full.initialSymbols input.datum ∧ -- The datum comes from the original Lisp source.
  Represents input.state.eval.data.heap setup.image.sourceRoot (compilerDatumValue input.datum) ∧ -- The initial heap represents that datum.
  EventBiosInitialImageRep setup.image input.state (loadEventBiosImage setup.image setup.world) setup.world -- Actual loaded RAM, heap, bindings and world match the source state.

structure SourceEvaluation (setup : CompilerSetup) (input : CompilerSourceInput) where
  output : AssemblyConcrete.RuntimeEvalState -- Expected final source state.
  result : Ptr -- Expected Lisp result pointer.
  observations : List X86.BiosEvent -- Expected ordered BIOS observations.
  languageObservations : List Lisp.IoEvent -- Expected language-level I/O observations.

def EvaluatesAccordingToSpecification {setup : CompilerSetup} {input : CompilerSourceInput}
    (evaluation : SourceEvaluation setup input) : Prop :=
  Language8086.Eval X86.readerMachineContext ⟨0,2⟩ input.state setup.image.sourceRoot
    setup.image.initialEnvironment evaluation.output evaluation.result
    evaluation.observations evaluation.languageObservations -- The exact original source evaluation relation.

def EvaluationFitsResources {input : CompilerSourceInput} (setup : CompilerSetup)
    (evaluation : SourceEvaluation setup input) : Prop :=
  X86.RuntimeEvalPaddedResourceBudget setup.policy 4096 input.state setup.image.sourceRoot
    setup.image.initialEnvironment evaluation.output evaluation.result
    evaluation.observations setup.sourceReserve -- The original finite evaluation/resource budget, without a successful machine run.

structure CompilerExecution where
  final : InputControl.State Memory -- One final controller state, including 8086 registers and RAM.
  count : Nat -- Number of steps in the original BIOS/architecture relations.
  events : List RunControl.Event -- Actual controller observations, kept distinct from BIOS observations.
  finalCursor : X86.Word -- Final cursor of the original keyboard environment.
  tree : Value -- Lisp value represented by the final source heap and machine result.

def ExecutesCompiledProgram (setup : CompilerSetup) (execution : CompilerExecution) : Prop :=
  RunControl.Steps setup.environment setup.profiles setup.haltProfile setup.waitProfile
    (.ordinary (fullImageCanonicalEventState (loadEventBiosImage setup.image setup.world)))
    execution.events (.ordinary execution.final) ∧ -- Actual original controller execution from the canonical loaded state.
  X86.ArchitectureCore.Steps execution.count (loadEventBiosImage setup.image setup.world)
    execution.final.bus.machine.arch -- Actual 8086 architectural execution with the same final machine.

def ReturnsExpectedValueAndState {setup : CompilerSetup} {input : CompilerSourceInput}
    (evaluation : SourceEvaluation setup input) (execution : CompilerExecution) : Prop :=
  ExitPost setup.image evaluation.output evaluation.result execution.final.bus.machine.arch evaluation.output.eval.world ∧ -- Complete original exit, RAM, stack, loaded code and result-pointer postcondition.
  EvaluatesAccordingToSpecification evaluation ∧ -- Retain the exact language-level source relation and its observations.
  AssemblyLisp.Eval (AssemblyConcrete.projectedEffects X86.readerMachineContext ⟨0,2⟩)
    input.state.eval setup.image.sourceRoot setup.image.initialEnvironment evaluation.output.eval
    evaluation.result evaluation.observations ∧ -- Retain the projected Lisp source semantics.
  Represents evaluation.output.eval.data.heap evaluation.result execution.tree ∧ -- The final source heap represents the returned Lisp value.
  EncodedMachineValue execution.final.bus.machine.arch
    (execution.final.bus.machine.arch.regs .ax) execution.tree -- AX and actual RAM encode that same value.

def ProducesExpectedIO {setup : CompilerSetup} {input : CompilerSourceInput}
    (evaluation : SourceEvaluation setup input) (execution : CompilerExecution) : Prop :=
  X86.BiosExecution execution.count (loadEventBiosImage setup.image setup.world)
    execution.final.bus.machine.arch setup.world evaluation.output.eval.world evaluation.observations ∧ -- Actual BIOS execution produces the specified final world and ordered events.
  X86.observeBiosEvents setup.world evaluation.observations = some evaluation.output.eval.world ∧ -- The event sequence reconstructs exactly the specified world.
  FullImageKeyboardEnvironment execution.final.bus.machine.arch evaluation.output.eval.world execution.finalCursor -- Preserve the complete original keyboard/queue/cursor environment.

/-- The compact interface retains one common input before quantifying over every evaluation. -/
def ReadableCompilerContract (setup : CompilerSetup) : Prop :=
  ∃ input, CorrectlyPrepared setup input ∧
    ∀ evaluation : SourceEvaluation setup input,
      EvaluatesAccordingToSpecification evaluation → EvaluationFitsResources setup evaluation →
      ∃ execution, ExecutesCompiledProgram setup execution ∧
        ReturnsExpectedValueAndState evaluation execution ∧ ProducesExpectedIO evaluation execution

/-- Exact original conclusion, before regrouping into the compact interface. -/
def OriginalCompilerContract (setup : CompilerSetup) : Prop :=
  ArchitectureDecodeStream (setup.image.code.map BitVec.toNat) ∧
  NativeSourceApplicationRelocationProvenance setup.image ∧
  ∃ (datum : Datum) (input : AssemblyConcrete.RuntimeEvalState),
    CompilerTextDatum setup.text Full.initialSymbols datum ∧
    Represents input.eval.data.heap setup.image.sourceRoot (compilerDatumValue datum) ∧
    EventBiosInitialImageRep setup.image input (loadEventBiosImage setup.image setup.world) setup.world ∧
    ∀ (output : AssemblyConcrete.RuntimeEvalState) (result : Ptr) (observations : List X86.BiosEvent) (languageObservations : List Lisp.IoEvent),
      Language8086.Eval X86.readerMachineContext ⟨0,2⟩ input setup.image.sourceRoot setup.image.initialEnvironment
        output result observations languageObservations →
      X86.RuntimeEvalPaddedResourceBudget setup.policy 4096 input setup.image.sourceRoot setup.image.initialEnvironment
        output result observations setup.sourceReserve →
      ∃ final count events finalCursor tree,
        RunControl.Steps setup.environment setup.profiles setup.haltProfile setup.waitProfile
          (.ordinary (fullImageCanonicalEventState (loadEventBiosImage setup.image setup.world))) events (.ordinary final) ∧
        X86.BiosExecution count (loadEventBiosImage setup.image setup.world) final.bus.machine.arch
          setup.world output.eval.world observations ∧
        X86.ArchitectureCore.Steps count (loadEventBiosImage setup.image setup.world) final.bus.machine.arch ∧
        X86.observeBiosEvents setup.world observations = some output.eval.world ∧
        ExitPost setup.image output result final.bus.machine.arch output.eval.world ∧
        Language8086.Eval X86.readerMachineContext ⟨0,2⟩ input setup.image.sourceRoot setup.image.initialEnvironment
          output result observations languageObservations ∧
        AssemblyLisp.Eval (AssemblyConcrete.projectedEffects X86.readerMachineContext ⟨0,2⟩)
          input.eval setup.image.sourceRoot setup.image.initialEnvironment output.eval result observations ∧
        Represents output.eval.data.heap result tree ∧
        EncodedMachineValue final.bus.machine.arch (final.bus.machine.arch.regs .ax) tree ∧
        FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor

/-- The readable conclusion is equivalent to the entire original conclusion, with identical witnesses. -/
theorem clean_compiler_contract_iff_original (setup : CompilerSetup) :
    ReadableCompilerContract setup ↔ OriginalCompilerContract setup := by
  constructor
  · rintro ⟨input, ⟨decoded, relocation, parsed, represented, initial⟩, runs⟩
    refine ⟨decoded, relocation, input.datum, input.state, parsed, represented, initial, ?_⟩
    intro output result observations languageObservations source resources
    obtain ⟨execution, ⟨run, architecture⟩, ⟨post, language, meaning, value, encoded⟩,
      ⟨bios, events, keyboard⟩⟩ := runs ⟨output, result, observations, languageObservations⟩ source resources
    exact ⟨execution.final, execution.count, execution.events, execution.finalCursor, execution.tree,
      run, bios, architecture, events, post, language, meaning, value, encoded, keyboard⟩
  · rintro ⟨decoded, relocation, datum, input, parsed, represented, initial, runs⟩
    refine ⟨⟨datum, input⟩, ⟨decoded, relocation, parsed, represented, initial⟩, ?_⟩
    intro evaluation source resources
    obtain ⟨final, count, events, cursor, tree, run, bios, architecture, observed,
      post, language, meaning, value, encoded, keyboard⟩ :=
      runs evaluation.output evaluation.result evaluation.observations evaluation.languageObservations source resources
    exact ⟨⟨final, count, events, cursor, tree⟩, ⟨run, architecture⟩,
      ⟨post, language, meaning, value, encoded⟩, ⟨bios, observed, keyboard⟩⟩

/-- All readable setup and premise choices are quantified, as in the original theorem. -/
def ReadableCompilerCorrect : Prop :=
  ∀ setup, CompilationSucceeds setup → ValidCompilerEnvironment setup → ReadableCompilerContract setup

/-- Full theorem equivalence checks all original premises, quantifiers and guarantees together. -/
theorem clean_compiler_correct_iff_original :
    ReadableCompilerCorrect ↔ EventBiosCompleteValueCorrect := by
  constructor
  · intro readable auxiliary profiles haltProfile waitProfile text image environment compiled world ram domain
    let setup : CompilerSetup := ⟨text, image, auxiliary, profiles, haltProfile, waitProfile, environment,
      world, domain.policy, domain.sourceReserve, domain.spare⟩
    have valid : ValidCompilerEnvironment setup := ⟨ram, domain.keyCapacity, domain.stackFloor, domain.nameSuffix⟩
    exact (clean_compiler_contract_iff_original setup).mp (readable setup compiled valid)
  · intro original setup compiled valid
    exact (clean_compiler_contract_iff_original setup).mpr
      (original setup.auxiliary setup.profiles setup.haltProfile setup.waitProfile compiled
        setup.world valid.ram (originalDomain setup valid))

/-- The actual compiler implements the source semantics under the unchanged explicit conditions. -/
theorem compiler_correct
    (setup : CompilerSetup) -- Original program, compiler image, execution platform and initial I/O.
    (compiled : CompilationSucceeds setup) -- Assume compilation succeeds (we aim to remove this assumption in the future).
    (environment : ValidCompilerEnvironment setup) : -- Original RAM platform, keyboard capacity and stack/symbol-region separation.
    ∃ input, -- Construct one common source initial state for all later evaluations.
      CorrectlyPrepared setup input ∧ -- Correct source representation, decoding, relocation and actual loaded image.
      ∀ evaluation : SourceEvaluation setup input, -- Any specified evaluation from that common source state.
        EvaluatesAccordingToSpecification evaluation → -- The original Lisp specification gives this result and observations.
        EvaluationFitsResources setup evaluation → -- This evaluation satisfies the original finite resource budget.
        ∃ execution, -- One actual execution with a common final machine and event sequence.
          ExecutesCompiledProgram setup execution ∧ -- Actual controller and 8086 execution from the canonical loaded image.
          ReturnsExpectedValueAndState evaluation execution ∧ -- Correct Lisp value, final RAM/state and retained source semantics.
          ProducesExpectedIO evaluation execution := by -- Exact BIOS observations and final world, with the original keyboard environment preserved.
  exact (clean_compiler_correct_iff_original.mpr eventBiosCompleteValueCorrect) setup compiled environment

end SlispCompiler.Correctness.ReadableCompiler

#print axioms SlispCompiler.Correctness.ReadableCompiler.clean_compiler_contract_iff_original
#print axioms SlispCompiler.Correctness.ReadableCompiler.clean_compiler_correct_iff_original
#print axioms SlispCompiler.Correctness.ReadableCompiler.compiler_correct
