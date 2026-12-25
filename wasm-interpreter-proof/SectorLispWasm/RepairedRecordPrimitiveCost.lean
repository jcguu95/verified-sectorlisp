import SectorLispWasm.PrimitiveCostConcrete
import SectorLispWasm.RepairedReadFieldSemantics
import SectorLispWasm.EvaluationCostProperties
import SectorLispWasm.ReadValueResetCorrect
import SectorLispWasm.PrintCost
import SectorLispWasm.SourceTraceEffects

namespace SectorLisp.WasmBridge

/-- Existing parser cost, with the corrected final record-derived field map. -/
def ReadFieldsCost (context : AssemblyReader.ReaderContext) (st out : AssemblyReader.ReaderState)
    (value : Ptr) (events : List X86.BiosEvent) (cost : Nat) : Prop :=
  ∃ parsed, ReadCost context st parsed value events cost ∧ out=AssemblyReader.refreshFields parsed

theorem read_fields_cost_erases {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadFieldsCost context st out value events cost) :
    AssemblyReader.ReadFields context st out value events := by
  obtain ⟨parsed,read,eq⟩:=source
  exact ⟨parsed,read_cost_erases context read,eq⟩

theorem read_fields_cost_exists {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadFields context st out value events) :
    ∃ cost, ReadFieldsCost context st out value events cost := by
  obtain ⟨parsed,read,eq⟩:=source
  obtain ⟨cost,costed⟩:=read_cost_exists context read
  exact ⟨cost,parsed,costed,eq⟩

/-- Concrete finite corrected READ/PRINT interfaces, with explicit SOURCE metadata
witnesses. Existential witnesses alone do not imply they match an actual runtime state. -/
def recordPrimitiveEffects (metadata : PrimitiveSourceMetadata) : AssemblyLisp.PrimitiveEffects where
  read st _arguments _first _environment out result events :=
    ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
      AssemblyReader.ReadFields browserReaderContext (readRawState reader) final result events
  print st arguments first environment out result events :=
    ∃ names, metadata.printerNames st names ∧
      AssemblyPrinter.PrintBuiltin browserPrintContext names st arguments first environment out result events

/-- The SAME metadata witnesses and finite specifications with source-only tick costs. -/
def recordPrimitiveCosts (metadata : PrimitiveSourceMetadata) : PrimitiveCostRelations where
  read st _arguments _first _environment out result events cost :=
    ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
      ReadFieldsCost browserReaderContext (readRawState reader) final result events cost
  print st arguments first environment out result events cost :=
    ∃ names, metadata.printerNames st names ∧
      PrintBuiltinCost browserPrintContext names st arguments first environment out result events cost

/-- Concrete finite corrected READ/PRINT supply all four source-cost contracts; no abstract
primitive cost, machine run or future state is assumed. Metadata coherence itself
is not inferred from these existential source witnesses. -/
theorem record_primitive_cost_spec (metadata : PrimitiveSourceMetadata) :
    PrimitiveCostSpec (recordPrimitiveEffects metadata) (recordPrimitiveCosts metadata) := by
  constructor
  · intro st arguments first environment out result events cost source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    exact ⟨reader,final,boundary,initial,finalEq,read_fields_cost_erases read⟩
  · intro st arguments first environment out result events cost source
    obtain ⟨names,spelling,print⟩:=source
    exact ⟨names,spelling,print_builtin_cost_erases browserPrintContext names print⟩
  · intro st arguments first environment out result events source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    obtain ⟨cost,certificate⟩:=read_fields_cost_exists read
    exact ⟨cost,reader,final,boundary,initial,finalEq,certificate⟩
  · intro st arguments first environment out result events source
    obtain ⟨names,spelling,print⟩:=source
    obtain ⟨cost,certificate⟩:=print_builtin_cost_exists browserPrintContext names print
    exact ⟨cost,names,spelling,certificate⟩

/-- Every finite Eval with corrected READ for these concrete READ/PRINT source interfaces has
its full source-only cost; no separate primitive completeness contract is an input. -/
theorem record_eval_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Eval (recordPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvalCost (recordPrimitiveEffects metadata) (recordPrimitiveCosts metadata)
      st expression environment out result events cost :=
  eval_cost_exists (record_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for the original saved-tail argument recursion. -/
theorem record_evlis_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evlis (recordPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvlisCost (recordPrimitiveEffects metadata) (recordPrimitiveCosts metadata)
      st expression environment out result events cost :=
  evlis_cost_exists (record_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for both original current-state clause branches. -/
theorem record_evcon_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evcon (recordPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvconCost (recordPrimitiveEffects metadata) (recordPrimitiveCosts metadata)
      st expression environment out result events cost :=
  evcon_cost_exists (record_primitive_cost_spec metadata) source

/-- Complete source-only cost existence for ALL original Apply constructors. -/
theorem record_apply_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Apply (recordPrimitiveEffects metadata) st function arguments environment out result events) :
    ∃ cost, ApplyCost (recordPrimitiveEffects metadata) (recordPrimitiveCosts metadata)
      st function arguments environment out result events cost :=
  apply_cost_exists (record_primitive_cost_spec metadata) source

/-- The SAME concrete metadata witnesses and finite READ/PRINT source specifications
also discharge both ordered source-observation contracts. This is source semantics,
not a proof that existential metadata matches initialized runtime memory. -/
theorem record_primitive_source_effects (metadata : PrimitiveSourceMetadata) :
    PrimitiveSourceEffects (recordPrimitiveEffects metadata) := by
  constructor
  · intro st out arguments first environment result events source
    obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
    obtain ⟨parsed,read,eq⟩:=read
    subst final
    have trace:=read_source_trace read
    change SourceTraceEffects reader.eval (AssemblyReader.refreshFields parsed).eval events at trace
    rw [initial,finalEq] at trace
    exact trace
  · intro st out arguments first environment result events source
    obtain ⟨names,spelling,print⟩:=source
    exact print_source_trace print

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.record_primitive_cost_spec
#print axioms SectorLisp.WasmBridge.record_eval_cost_exists
#print axioms SectorLisp.WasmBridge.record_evlis_cost_exists
#print axioms SectorLisp.WasmBridge.record_evcon_cost_exists
#print axioms SectorLisp.WasmBridge.record_apply_cost_exists

#print axioms SectorLisp.WasmBridge.record_primitive_source_effects

#print axioms SectorLisp.WasmBridge.read_fields_cost_erases
#print axioms SectorLisp.WasmBridge.read_fields_cost_exists
