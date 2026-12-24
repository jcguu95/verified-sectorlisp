import SectorLispWasm.EvaluationCostProperties
import SectorLispWasm.ReadValueResetCorrect
import SectorLispWasm.PrintCost
import SectorLispWasm.SourceTraceEffects

namespace SectorLisp.WasmBridge

/-- A SOURCE metadata family, with no machine execution or post-state in its type.
The reader boundary must retain ordered records/frontier/pending; printer names must
match the source state's symbol spelling. Coherence with actual initialized memory
and through EVERY evaluator child remains an explicit later invariant. -/
structure PrimitiveSourceMetadata where
  readerBoundary : AssemblyLisp.EvalState → AssemblyReader.ReaderState → Prop
  printerNames : AssemblyLisp.EvalState → X86.SymbolNames → Prop

/-- Concrete finite original READ/PRINT interfaces, with explicit SOURCE metadata
witnesses. Existential witnesses alone do not imply they match an actual runtime state. -/
def originalPrimitiveEffects (metadata : PrimitiveSourceMetadata) : AssemblyLisp.PrimitiveEffects where
  read st _arguments _first _environment out result events :=
    ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
      AssemblyReader.Read browserReaderContext (readRawState reader) final result events
  print st arguments first environment out result events :=
    ∃ names, metadata.printerNames st names ∧
      AssemblyPrinter.PrintBuiltin browserPrintContext names st arguments first environment out result events

/-- The SAME metadata witnesses and finite specifications with source-only tick costs. -/
def originalPrimitiveCosts (metadata : PrimitiveSourceMetadata) : PrimitiveCostRelations where
  read st _arguments _first _environment out result events cost :=
    ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
      ReadCost browserReaderContext (readRawState reader) final result events cost
  print st arguments first environment out result events cost :=
    ∃ names, metadata.printerNames st names ∧
      PrintBuiltinCost browserPrintContext names st arguments first environment out result events cost

/-- Concrete finite READ/PRINT supply all four source-cost contracts; no abstract
primitive cost, machine run or future state is assumed. Metadata coherence itself
is not inferred from these existential source witnesses. -/
theorem original_primitive_cost_spec (metadata : PrimitiveSourceMetadata) :
    PrimitiveCostSpec (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) := by
  constructor
  · intro st arguments first environment out result events cost source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    exact ⟨reader,final,boundary,initial,finalEq,read_cost_erases browserReaderContext read⟩
  · intro st arguments first environment out result events cost source
    obtain ⟨names,spelling,print⟩:=source
    exact ⟨names,spelling,print_builtin_cost_erases browserPrintContext names print⟩
  · intro st arguments first environment out result events source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    obtain ⟨cost,certificate⟩:=read_cost_exists browserReaderContext read
    exact ⟨cost,reader,final,boundary,initial,finalEq,certificate⟩
  · intro st arguments first environment out result events source
    obtain ⟨names,spelling,print⟩:=source
    obtain ⟨cost,certificate⟩:=print_builtin_cost_exists browserPrintContext names print
    exact ⟨cost,names,spelling,certificate⟩

/-- Every finite original Eval for these concrete READ/PRINT source interfaces has
its full source-only cost; no separate primitive completeness contract is an input. -/
theorem original_eval_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Eval (originalPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st expression environment out result events cost :=
  eval_cost_exists (original_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for the original saved-tail argument recursion. -/
theorem original_evlis_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evlis (originalPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st expression environment out result events cost :=
  evlis_cost_exists (original_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for both original current-state clause branches. -/
theorem original_evcon_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evcon (originalPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st expression environment out result events cost :=
  evcon_cost_exists (original_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for ALL original Apply constructors. -/
theorem original_apply_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events) :
    ∃ cost, ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st function arguments environment out result events cost :=
  apply_cost_exists (original_primitive_cost_spec metadata) source

/-- The SAME concrete metadata witnesses and finite READ/PRINT source specifications
also discharge both ordered source-observation contracts. This is source semantics,
not a proof that existential metadata matches initialized runtime memory. -/
theorem original_primitive_source_effects (metadata : PrimitiveSourceMetadata) :
    PrimitiveSourceEffects (originalPrimitiveEffects metadata) := by
  constructor
  · intro st out arguments first environment result events source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    have trace:=read_source_trace read
    change SourceTraceEffects reader.eval final.eval events at trace
    rw [initial,finalEq] at trace
    exact trace
  · intro st out arguments first environment result events source
    obtain ⟨names,spelling,print⟩:=source
    exact print_source_trace print

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.original_primitive_cost_spec
#print axioms SectorLisp.WasmBridge.original_eval_cost_exists
#print axioms SectorLisp.WasmBridge.original_evlis_cost_exists
#print axioms SectorLisp.WasmBridge.original_evcon_cost_exists
#print axioms SectorLisp.WasmBridge.original_apply_cost_exists

#print axioms SectorLisp.WasmBridge.original_primitive_source_effects
