import SectorLispWasm.PrimitiveCostConcrete
import SectorLispWasm.RepairedRawReadSource
import SectorLispWasm.EvaluationCostProperties
import SectorLispWasm.PrintCost
import SectorLispWasm.SourceTraceEffects

namespace SectorLisp.WasmBridge.RepairedReader

/-- Existing parser cost, with the decoder-admitted final raw field map. -/
def ReadRawFieldsCost (context : AssemblyReader.ReaderContext) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∃ parsed, ReadCost context st parsed value events cost ∧ out=refreshRawFields parsed

theorem read_raw_fields_cost_erases {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadRawFieldsCost context st out value events cost) :
    ReadRawFields context st out value events := by
  obtain ⟨parsed,read,eq⟩:=source
  exact ⟨parsed,read_cost_erases context read,eq⟩

theorem read_raw_fields_cost_exists {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : ReadRawFields context st out value events) :
    ∃ cost, ReadRawFieldsCost context st out value events cost := by
  obtain ⟨parsed,read,eq⟩:=source
  obtain ⟨cost,costed⟩:=read_cost_exists context read
  exact ⟨cost,parsed,costed,eq⟩

/-- Concrete finite raw READ and original PRINT interfaces, with explicit SOURCE metadata
witnesses. Existential witnesses alone do not imply they match an actual runtime state. -/
def rawPrimitiveEffects (metadata : PrimitiveSourceMetadata) : AssemblyLisp.PrimitiveEffects where
  read st _arguments _first _environment out result events :=
    ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
      ReadRawFields browserReaderContext (readRawState reader) final result events
  print st arguments first environment out result events :=
    ∃ names, metadata.printerNames st names ∧
      AssemblyPrinter.PrintBuiltin browserPrintContext names st arguments first environment out result events

/-- The SAME metadata witnesses and finite specifications with source-only tick costs. -/
def rawPrimitiveCosts (metadata : PrimitiveSourceMetadata) : PrimitiveCostRelations where
  read st _arguments _first _environment out result events cost :=
    ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
      ReadRawFieldsCost browserReaderContext (readRawState reader) final result events cost
  print st arguments first environment out result events cost :=
    ∃ names, metadata.printerNames st names ∧
      PrintBuiltinCost browserPrintContext names st arguments first environment out result events cost

/-- Concrete finite raw READ and original PRINT supply all four source-cost contracts; no abstract
primitive cost, machine run or future state is assumed. Metadata coherence itself
is not inferred from these existential source witnesses. -/
theorem raw_primitive_cost_spec (metadata : PrimitiveSourceMetadata) :
    PrimitiveCostSpec (rawPrimitiveEffects metadata) (rawPrimitiveCosts metadata) := by
  constructor
  · intro st arguments first environment out result events cost source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    exact ⟨reader,final,boundary,initial,finalEq,read_raw_fields_cost_erases read⟩
  · intro st arguments first environment out result events cost source
    obtain ⟨names,spelling,print⟩:=source
    exact ⟨names,spelling,print_builtin_cost_erases browserPrintContext names print⟩
  · intro st arguments first environment out result events source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    obtain ⟨cost,certificate⟩:=read_raw_fields_cost_exists read
    exact ⟨cost,reader,final,boundary,initial,finalEq,certificate⟩
  · intro st arguments first environment out result events source
    obtain ⟨names,spelling,print⟩:=source
    obtain ⟨cost,certificate⟩:=print_builtin_cost_exists browserPrintContext names print
    exact ⟨cost,names,spelling,certificate⟩

/-- Every finite Eval with raw-field READ for these concrete READ/PRINT source interfaces has
its full source-only cost; no separate primitive completeness contract is an input. -/
theorem raw_eval_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Eval (rawPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvalCost (rawPrimitiveEffects metadata) (rawPrimitiveCosts metadata)
      st expression environment out result events cost :=
  eval_cost_exists (raw_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for the original saved-tail argument recursion. -/
theorem raw_evlis_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evlis (rawPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvlisCost (rawPrimitiveEffects metadata) (rawPrimitiveCosts metadata)
      st expression environment out result events cost :=
  evlis_cost_exists (raw_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for both original current-state clause branches. -/
theorem raw_evcon_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evcon (rawPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvconCost (rawPrimitiveEffects metadata) (rawPrimitiveCosts metadata)
      st expression environment out result events cost :=
  evcon_cost_exists (raw_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for ALL original Apply constructors. -/
theorem raw_apply_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Apply (rawPrimitiveEffects metadata) st function arguments environment out result events) :
    ∃ cost, ApplyCost (rawPrimitiveEffects metadata) (rawPrimitiveCosts metadata)
      st function arguments environment out result events cost :=
  apply_cost_exists (raw_primitive_cost_spec metadata) source

/-- The SAME concrete metadata witnesses and finite READ/PRINT source specifications
also discharge both ordered source-observation contracts. This is source semantics,
not a proof that existential metadata matches initialized runtime memory. -/
theorem raw_primitive_source_effects (metadata : PrimitiveSourceMetadata) :
    PrimitiveSourceEffects (rawPrimitiveEffects metadata) := by
  constructor
  · intro st out arguments first environment result events source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    obtain ⟨parsed,read,eq⟩:=read
    subst final
    have trace:=read_source_trace read
    change SourceTraceEffects reader.eval (refreshRawFields parsed).eval events at trace
    rw [initial,finalEq] at trace
    exact trace
  · intro st out arguments first environment result events source
    obtain ⟨names,spelling,print⟩:=source
    exact print_source_trace print

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_primitive_cost_spec
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_eval_cost_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_evlis_cost_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_evcon_cost_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_cost_exists

#print axioms SectorLisp.WasmBridge.RepairedReader.raw_primitive_source_effects

#print axioms SectorLisp.WasmBridge.RepairedReader.read_raw_fields_cost_erases
#print axioms SectorLisp.WasmBridge.RepairedReader.read_raw_fields_cost_exists
