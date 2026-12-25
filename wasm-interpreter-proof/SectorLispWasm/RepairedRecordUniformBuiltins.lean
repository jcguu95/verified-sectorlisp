import SectorLispWasm.RepairedRecordUniformPrimitives
import SectorLispWasm.RepairedRecordNamedPrimitiveSource

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- All seven builtin constructors return the same full record-derived state
contract. Source capacity and the raw16-bit PRINT result window are explicit;
this does not discharge the source certificate or full interpreter duties. -/
theorem record_uniform_primitive (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {symbol : Nat} {arguments environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : RecordNamedApplyCost metadata st (.atom symbol) arguments environment out result events cost before after)
    (ceiling : EvaluationCeiling) (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (capacity : out.data.next≤ceiling.heap) (atomCapacity : after.finish≤ceiling.atoms)
    (window : st.data.next≤8192) :
    RecordEvaluationSimulation env bounds b st out before after result events cost ceiling
      (applyCall (.atom symbol) arguments environment) := by
  cases source with
  | resolve kind lookup child => exact False.elim (notResolve kind)
  | eq kind found secondFound => exact record_uniform_apply_eq env bounds b before st symbol _ _ _ _ _ _ ceiling kind found secondFound
  | cons kind found secondFound => exact record_uniform_apply_cons env bounds b before st symbol _ _ _ _ _ _ ceiling kind found secondFound capacity
  | atom kind found => exact record_uniform_apply_atom env bounds b before st symbol _ _ _ _ ceiling kind found
  | car kind found field => exact record_uniform_apply_car env bounds b before st symbol _ _ _ _ _ _ ceiling kind found field
  | cdr kind found field => exact record_uniform_apply_cdr env bounds b before st symbol _ _ _ _ _ _ ceiling kind found field
  | read kind found read =>
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using record_named_source_read_simulation env bounds b read kind found ceiling fuel steps pending hits s m caller w dynamic
      (by simpa only [Nat.add_comm] using inputs) capacity atomCapacity
  | print kind found print =>
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using record_named_source_print_simulation env bounds b printer bindings print kind found ceiling fuel steps pending hits s m caller w dynamic
      (by simpa only [Nat.add_comm] using inputs) window

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_primitive
