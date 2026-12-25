import SectorLispWasm.RepairedPrintCanonicalResult
import SectorLispWasm.RepairedRecordPrintResult
import SectorLispWasm.RepairedRecordCertifiedSourceCost

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Every valid original result encoding admits a canonical live result in
the SAME heap. Small cell results are retained; larger AX aliases need not
denote the same pointer. The whole heap is not bounded by the PRINT window. -/
theorem print_pointer_canonical {next : Nat} {pointer : Ptr}
    (valid : X86.PtrInHeap next pointer) :
    ∃ result, PrintResultFits result ∧ X86.PtrInHeap next result ∧
      X86.encodePtr result = X86.encodePtr pointer := by
  cases pointer with
  | atom symbol => exact ⟨.atom symbol,valid,valid,rfl⟩
  | cell index =>
    by_cases small : index < 8192
    · exact ⟨.cell index,small,valid,rfl⟩
    · have accepted : (X86.encodePtr (.cell index)).toNat < 32768 ∨
          (X86.encodePtr (.cell index)).toNat % 4 = 0 := by
        right
        simp only [X86.encodePtr,X86.encodeCell,BitVec.toNat_ofNat]
        omega
      obtain ⟨result,fits,same⟩ := print_word_canonical (X86.encodePtr (.cell index)) accepted
      refine ⟨result,fits,?_,same⟩
      cases result with
      | atom symbol => exact fits
      | cell address =>
        change address < 8192 at fits
        change index < next at valid
        change address < next
        omega

/-- The canonical result is admitted by the same original source primitive,
with exactly the same recursive PRINT execution, cost, state and events.
This proves existence of an admissible canonical source result, not equality
with every large-heap alias chosen by the original relation. -/
theorem print_builtin_cost_canonical {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st out : AssemblyLisp.EvalState} {arguments first environment pointer : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names st arguments first environment out pointer events cost) :
    ∃ result, PrintResultFits result ∧
      PrintBuiltinCost context names st arguments first environment out result events cost ∧
      X86.encodePtr result = X86.encodePtr pointer := by
  obtain ⟨registers,requests,execution,returned,valid,state,eventsEq⟩ := source
  obtain ⟨result,fits,live,same⟩ := print_pointer_canonical valid
  exact ⟨result,fits,⟨registers,requests,execution,returned.trans same.symm,live,state,eventsEq⟩,same⟩

/-- Retain the exact named source boundaries and metadata while deriving a
canonical PRINT result. No machine state or result-width premise is needed. -/
theorem record_named_print_cost_canonical {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment pointer : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedPrintCost metadata st arguments first environment out pointer events cost before after) :
    ∃ result, PrintResultFits result ∧
      RecordNamedPrintCost metadata st arguments first environment out result events cost before after ∧
      X86.encodePtr result = X86.encodePtr pointer := by
  obtain ⟨result,fits,print,same⟩ := print_builtin_cost_canonical source.2.2
  exact ⟨result,fits,⟨source.1,source.2.1,print⟩,same⟩

/-- Construct the PRINT branch of the existing all18 source certificate from
an original named PRINT and INITIAL source resources. Final resources and
canonical result width are derived; no future machine run is a premise. -/
theorem record_apply_print_certificate_exists {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {arguments first rest environment pointer : Ptr}
    {events : List X86.BiosEvent} {cost symbol : Nat} {before after : SourceNames}
    (source : RecordNamedPrintCost metadata st arguments first environment out pointer events cost before after)
    (kind : AssemblyLisp.builtinKind symbol = .print)
    (found : AssemblyLisp.fetch st arguments = some (first,rest))
    (resources : SourceNodeResources ceiling st before) :
    ∃ result, PrintResultFits result ∧ RecordCertifiedApplyCost metadata ceiling st (.atom symbol)
      arguments environment out result events (1+cost) before after := by
  obtain ⟨result,fits,named,same⟩ := record_named_print_cost_canonical source
  obtain ⟨registers,requests,execution,returned,valid,state,eventEq⟩ := named.2.2
  have final : SourceNodeResources ceiling out after := by
    rw [state,named.1]
    exact ⟨resources.heap,resources.atoms⟩
  exact ⟨result,fits,.print kind found named fits final⟩

/-- Construct the actual complete Apply19 PRINT execution with an admissible
canonical source result. The original source pointer can be any valid AX
alias; no PrintResultFits or future machine execution is an input. Existing
runtime/name-memory and finite host/resource duties remain explicit. -/
theorem record_named_print_simulation_canonical (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first rest environment pointer : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RecordNamedPrintCost metadata st arguments first environment out pointer events cost before after)
    (kind : AssemblyLisp.builtinKind symbol = .print)
    (found : AssemblyLisp.fetch st arguments = some (first,rest))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (store : StoreRecord)
    (memory : Memory) (caller : Frame) (world : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RecordEvaluationInputs env bounds st events (cost+1) ceiling before fuel steps pending hits
      store caller memory world dynamic) :
    ∃ result, PrintResultFits result ∧
      RecordNamedPrintCost metadata st arguments first environment out result events cost before after ∧
      RecordEvaluationResult env bounds b out after result events (cost+1) ceiling
        (applyCall (.atom symbol) arguments environment caller) fuel steps store caller memory world := by
  obtain ⟨result,fits,named,same⟩ := record_named_print_cost_canonical source
  exact ⟨result,fits,named,record_named_source_print_result_bounded env bounds b printer bindings
    named kind found ceiling fuel steps pending hits store memory caller world dynamic inputs fits⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.print_pointer_canonical
#print axioms SectorLisp.WasmBridge.RepairedReader.print_builtin_cost_canonical
#print axioms SectorLisp.WasmBridge.RepairedReader.record_named_print_cost_canonical
#print axioms SectorLisp.WasmBridge.RepairedReader.record_apply_print_certificate_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.record_named_print_simulation_canonical
