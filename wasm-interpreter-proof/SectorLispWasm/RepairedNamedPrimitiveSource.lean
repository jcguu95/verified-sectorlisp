import SectorLispWasm.RepairedNamedApplyRead
import SectorLispWasm.RepairedNamedEvaluation
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.NamedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The ORIGINAL dispatch interval admits exactly this READ tag. -/
theorem builtin_read_symbol {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.read) : symbol=23 := by
  by_cases same : symbol=23
  · exact same
  · simp only [AssemblyLisp.builtinKind,if_neg same] at kind
    repeat first | contradiction | split at kind

/-- The ORIGINAL dispatch interval admits exactly this PRINT tag. -/
theorem builtin_print_symbol {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.print) : symbol=28 := by
  by_cases same : symbol=28
  · exact same
  · simp only [AssemblyLisp.builtinKind,if_neg same] at kind
    repeat first | contradiction | split at kind

/-- A named SOURCE primitive READ witness directly supplies its actual Apply19
execution. CURRENT named state fixes record correspondence; no callee IH or extra
per-call SOURCE record certificate is assumed. Final source capacities remain explicit. -/
theorem named_source_read_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedReadCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.read) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds st events (cost+1) ceiling fuel before.finish steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env bounds st before fuel steps pending hits s m dynamic)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms) :
    NamedEvaluationResult env bounds b out after result events (cost+1) ceiling
      (applyCall (.atom symbol) arguments environment caller) fuel steps s caller m w := by
  have same:=builtin_read_symbol kind
  subst symbol
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩:=source
  subst st; subst out; subst before; subst after
  exact evaluation_apply_read_named env bounds b read arguments first tail environment found ceiling fuel steps pending hits
    s m caller w dynamic inputs named heapBound atomBound

/-- The SOURCE named PRINT witness supplies complete actual Apply19 PRINT28 and
retains its name boundary. PrintMemory is derived from CURRENT state. Original
source heap window and concrete printer bindings remain explicit. -/
theorem named_source_print_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedPrintCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds st events (cost+1) ceiling fuel before.finish steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env bounds st before fuel steps pending hits s m dynamic)
    (window : st.data.next≤8192) :
    NamedEvaluationResult env bounds b out after result events (cost+1) ceiling
      (applyCall (.atom symbol) arguments environment caller) fuel steps s caller m w := by
  have same:=builtin_print_symbol kind
  subst symbol
  obtain ⟨same,spelling,print⟩:=source
  subst after
  exact evaluation_apply_print_named env bounds b printer bindings st out before arguments first tail environment result
    events cost print found ceiling fuel steps pending hits s m caller w dynamic inputs named window

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_read_symbol
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_print_symbol
#print axioms SectorLisp.WasmBridge.RepairedReader.named_source_read_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.named_source_print_simulation
