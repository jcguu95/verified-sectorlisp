import SectorLispWasm.RepairedRecordPrimitiveLift
import SectorLispWasm.RepairedRawPrintWordSimulation

namespace SectorLisp.WasmBridge.FieldLift
open Wasm RepairedReader SlispCompiler.Wasm

/-- Original partial-field PRINT reaches the actual raw recursive machine
contract at its exact AX word. The same metadata family and both carried
boundaries are retained; initial partial coherence and metadata stability are
explicit. Arbitrary original typed aliases are not claimed equal. -/
theorem print_word_simulation (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {arguments first rest environment pointer : Ptr}
    {events : List X86.BiosEvent} {cost symbol : Nat} {before after : SourceNames}
    (source : RecordNamedPrintCost metadata st arguments first environment out pointer events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (ceiling : EvaluationCeiling) :
    RawRecordNamedPrintCost metadata (state before st) arguments first environment (state after out)
      (decodePrintWord (X86.encodePtr pointer)) events cost before after ∧
    RawRecordEvaluationSimulation env bounds b (state before st) (state after out) before after
      (decodePrintWord (X86.encodePtr pointer)) events (cost+1) ceiling (applyCall (.atom symbol) arguments environment) := by
  have lifted := (print stable source coherent).2
  exact raw_named_print_word_simulation env bounds b printer bindings lifted kind (fetch coherent found) ceiling

/-- The same original partial-field source constructs the PRINT branch of the
all18 raw certificates with its exact decoded AX result. Final source resources
and result width are derived; no future run/certificate is a premise. -/
theorem print_word_certificate {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {ceiling : EvaluationCeiling} {st out : AssemblyLisp.EvalState}
    {arguments first rest environment pointer : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    {before after : SourceNames}
    (source : RecordNamedPrintCost metadata st arguments first environment out pointer events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (resources : SourceNodeResources ceiling st before) :
    RawRecordCertifiedApplyCost metadata ceiling (state before st) (.atom symbol) arguments environment
      (state after out) (decodePrintWord (X86.encodePtr pointer)) events (1+cost) before after := by
  have lifted := (print stable source coherent).2
  have rawResources : SourceNodeResources ceiling (state before st) before := ⟨resources.heap,resources.atoms⟩
  exact raw_named_print_word_certificate lifted kind (fetch coherent found) rawResources

end SectorLisp.WasmBridge.FieldLift
#print axioms SectorLisp.WasmBridge.FieldLift.print_word_simulation
#print axioms SectorLisp.WasmBridge.FieldLift.print_word_certificate
