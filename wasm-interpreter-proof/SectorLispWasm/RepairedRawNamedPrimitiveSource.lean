import SectorLispWasm.RepairedRawEvaluationSimulation
import SectorLispWasm.RepairedRawApplyRead
import SectorLispWasm.RepairedRawPrint
import SectorLispWasm.RepairedRawNamedSourceCost
import SectorLispWasm.RepairedNamedPrimitiveSource

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Corrected named READ supplies the complete actual Apply19 execution and
full common result. Its final source capacities remain explicit certificates. -/
theorem raw_record_named_source_read_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.read) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RawRecordEvaluationInputs env bounds st events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms) :
    RawRecordEvaluationResult env bounds b out after result events (cost+1) ceiling
      (applyCall (.atom symbol) arguments environment caller) fuel steps s caller m w := by
  have same:=builtin_read_symbol kind
  subst symbol
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩:=source
  subst st;subst out;subst before;subst after
  obtain ⟨actions,s',m',w',dynamic',run,state,encoded,growth,effects,input⟩:=
    raw_apply_read_correct env bounds b read arguments first tail environment found fuel steps pending hits s m caller
      w dynamic inputs.state inputs.limits (Nat.le_trans heapBound inputs.heapSpace)
      (Nat.le_trans atomBound inputs.atomSpace) inputs.queueBound inputs.enough inputs.instanceEq inputs.input
      inputs.valid inputs.noMutations (by simpa only [hitWorld] using inputs.outputRoom)
      (by simpa only [hitWorld] using inputs.eventRoom)
  exact ⟨actions,s',m',w',extendedByte final.pending,hits,dynamic',run,state,heapBound,atomBound,encoded,growth,effects,input⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_record_named_source_read_simulation
