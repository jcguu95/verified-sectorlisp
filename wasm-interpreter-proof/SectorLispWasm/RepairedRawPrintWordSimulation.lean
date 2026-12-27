import SectorLispWasm.RepairedRawPrintResult
import SectorLispWasm.RepairedPrintWordDecode
import SectorLispWasm.RepairedRawCertifiedSourceCost

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Keep the exact raw named PRINT boundary, metadata, recursive execution,
state and events, with the typed interpretation of the actual original AX word.
The original pointer is arbitrary; it is not equated with the decoded pointer. -/
theorem raw_named_print_word_source {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first environment pointer : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out pointer events cost before after) :
    RawRecordNamedPrintCost metadata st arguments first environment out
      (decodePrintWord (X86.encodePtr pointer)) events cost before after ∧
    PrintResultFits (decodePrintWord (X86.encodePtr pointer)) ∧
    runtimeWord (decodePrintWord (X86.encodePtr pointer))=(X86.encodePtr pointer).setWidth 32 := by
  obtain ⟨print,fits⟩ := print_builtin_word_decode source.2.2
  obtain ⟨registers,requests,execution,returned,valid,state,eventEq⟩ := source.2.2
  have same := (decode_print_pointer valid).2.2
  exact ⟨⟨source.1,source.2.1,print⟩,fits,by rw [←runtime_word16_result fits,same]⟩

/-- Construct the actual PRINT branch of the all18 raw source certificates
from arbitrary original aliases and initial source resources. Final resources
and returned-word width are derived; no machine run or width premise is added. -/
theorem raw_named_print_word_certificate {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first rest environment pointer : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out pointer events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (resources : SourceNodeResources ceiling st before) :
    RawRecordCertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment out
      (decodePrintWord (X86.encodePtr pointer)) events (1+cost) before after := by
  obtain ⟨named,fits,word⟩ := raw_named_print_word_source source
  obtain ⟨registers,requests,execution,returned,valid,state,eventEq⟩ := named.2.2
  have final : SourceNodeResources ceiling out after := by
    rw [state,named.1]
    exact ⟨resources.heap,resources.atoms⟩
  exact .print kind found named fits final

/-- Arbitrary original PRINT aliases now have the complete common raw recursive
simulation contract at their actual decoded word. Full metadata and both source
name boundaries are unchanged. Recursive typed pointer/EQ transport is a separate
duty: this does not replace an pointer with an equal typed pointer. -/
theorem raw_named_print_word_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first rest environment pointer : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out pointer events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (ceiling : EvaluationCeiling) :
    RawRecordNamedPrintCost metadata st arguments first environment out
      (decodePrintWord (X86.encodePtr pointer)) events cost before after ∧
    RawRecordEvaluationSimulation env bounds b st out before after
      (decodePrintWord (X86.encodePtr pointer)) events (cost+1) ceiling (applyCall (.atom symbol) arguments environment) := by
  obtain ⟨named,fits,word⟩ := raw_named_print_word_source source
  refine ⟨named,?_⟩
  intro fuel steps pending hits s m caller w dynamic inputs
  exact raw_record_named_source_print_result_bounded env bounds b printer bindings named kind found ceiling
    fuel steps pending hits s m caller w dynamic inputs fits

/-- Complete actual Apply19 PRINT28 returns exactly the zero-extended original
AX word for every original pointer, with common raw fields, literal source heap,
carried records, unchanged memory, exact fuel/steps and ordered host observations.
No result-fit, global heap-window, future run or synthetic callee premise is used.
Finite runtime/host resource bounds remain the existing explicit duties. -/
theorem raw_apply_print_alias_word (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st out : AssemblyLisp.EvalState) (names : SourceNames)
    (arguments first tail environment pointer : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out pointer events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : cost+1≤fuel)
    (noMutations : w.mutations=[]) (outputRoom : w.output.length+events.length≤262144)
    (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩
      ⟨s',caller,[const32 ((X86.encodePtr pointer).setWidth 32)],w'⟩ ∧
      RawRecordEvaluationState env bounds out names (fuel-(cost+1))
        (steps+BitVec.ofNat 32 (cost+1)) pending hits s' m dynamic ∧
      PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out
        (decodePrintWord (X86.encodePtr pointer)) events cost ∧
      Encodable (decodePrintWord (X86.encodePtr pointer)) ∧ EvaluationEffects w w' events := by
  obtain ⟨print,fits⟩ := print_builtin_word_decode source
  obtain ⟨registers,requests,execution,returned,valid,outEq,eventEq⟩ := source
  have same := (decode_print_pointer valid).2.2
  have word : runtimeWord (decodePrintWord (X86.encodePtr pointer))=(X86.encodePtr pointer).setWidth 32 := by
    rw [←runtime_word16_result fits,same]
  obtain ⟨actions,s',w',run,final,encoded,effects⟩ := raw_apply_print_result_bounded env bounds b printer bindings
    st out names arguments first tail environment (decodePrintWord (X86.encodePtr pointer)) events cost
    print found fuel steps pending hits s m caller w dynamic state instanceEq enough fits noMutations outputRoom eventRoom
  rw [word] at run
  exact ⟨actions,s',w',run,final,print,encoded,effects⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_named_print_word_source
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_named_print_word_certificate
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_named_print_word_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_print_alias_word
