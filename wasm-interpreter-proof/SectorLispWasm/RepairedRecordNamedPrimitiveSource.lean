import SectorLispWasm.RepairedRecordEvaluationSimulation
import SectorLispWasm.RepairedRecordApplyRead
import SectorLispWasm.RepairedRecordPrint
import SectorLispWasm.RepairedRecordNamedSourceCost
import SectorLispWasm.RepairedNamedPrimitiveSource

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Corrected named READ supplies the complete actual Apply19 execution and
full common result. Its final source capacities remain explicit certificates. -/
theorem record_named_source_read_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RecordNamedReadCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.read) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RecordEvaluationInputs env bounds st events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms) :
    RecordEvaluationResult env bounds b out after result events (cost+1) ceiling
      (applyCall (.atom symbol) arguments environment caller) fuel steps s caller m w := by
  have same:=builtin_read_symbol kind
  subst symbol
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩:=source
  subst st;subst out;subst before;subst after
  obtain ⟨actions,s',m',w',dynamic',run,state,encoded,growth,effects,input⟩:=
    record_apply_read_correct env bounds b read arguments first tail environment found fuel steps pending hits s m caller
      w dynamic inputs.state inputs.limits (Nat.le_trans heapBound inputs.heapSpace)
      (Nat.le_trans atomBound inputs.atomSpace) inputs.queueBound inputs.enough inputs.instanceEq inputs.input
      inputs.valid inputs.noMutations (by simpa only [hitWorld] using inputs.outputRoom)
      (by simpa only [hitWorld] using inputs.eventRoom)
  exact ⟨actions,s',m',w',extendedByte final.pending,hits,dynamic',run,state,heapBound,atomBound,encoded,growth,effects,input⟩

/-- Current record bytes supply PRINT names; the complete Apply19 call returns
the same recursive contract. The original16-bit result window is explicit. -/
theorem record_named_source_print_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RecordNamedPrintCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RecordEvaluationInputs env bounds st events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic)
    (window : st.data.next≤8192) :
    RecordEvaluationResult env bounds b out after result events (cost+1) ceiling
      (applyCall (.atom symbol) arguments environment caller) fuel steps s caller m w := by
  have same:=builtin_print_symbol kind
  subst symbol
  obtain ⟨same,spelling,print⟩:=source
  subst after
  have enough : cost+1≤fuel := by have budget:=inputs.enough;omega
  have outputRoom : w.output.length+events.length≤262144 := by
    obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=print
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq]
      simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom
    rw [filtered] at room
    omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=record_apply_print_correct env bounds b printer bindings
    st out before arguments first tail environment result events cost print found fuel steps pending hits s m caller w dynamic
    inputs.state inputs.instanceEq enough window inputs.noMutations outputRoom eventRoom
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=print
  have heapBound : out.data.next≤ceiling.heap := by simpa only [outEq,AssemblyPrinter.printedState] using inputs.heapBound
  have keys : out.world.keys=st.world.keys := by rw [outEq];rfl
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq]
    simp [List.filterMap_map,biosInput,Function.comp_def]
  exact ⟨actions,s',m,w',pending,hits,dynamic,run,state,heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,
    effects.remainingInput inputs.input (by simp only [keys,noInput,List.nil_append])⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_named_source_read_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.record_named_source_print_simulation
