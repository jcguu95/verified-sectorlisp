import SectorLispWasm.RepairedRecordPrintResult
import SectorLispWasm.RepairedRawPrint
import SectorLispWasm.RepairedRawEvaluationSimulation
import SectorLispWasm.RepairedRawNamedSourceCost

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete actual PRINT Apply19/PRINT28 preserves record-coherent state and
ordered I/O. All existing finite host/layout bounds remain explicit. -/
theorem raw_apply_print_result_bounded (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st out : AssemblyLisp.EvalState) (names : SourceNames)
    (arguments first tail environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : cost+1≤fuel) (fits : PrintResultFits result)
    (noMutations : w.mutations=[]) (outputRoom : w.output.length+events.length≤262144)
    (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      RawRecordEvaluationState env bounds out names (fuel-(cost+1))
        (steps+BitVec.ofNat 32 (cost+1)) pending hits s' m dynamic ∧
      Encodable result ∧ EvaluationEffects w w' events := by
  have originalSource:=source
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=source
  obtain ⟨actions,s',w',run,post,memory,effects,frame⟩:=
    apply_print_result_bounded env printer b bindings st out names.spelling m state.memory state.printMemory
      arguments first tail environment result events cost found originalSource fuel names.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller w
      state.runtime instanceEq enough fits noMutations outputRoom eventRoom
  have cacheEq : out.cache=st.cache := by rw [outEq];rfl
  have final : RawRecordEvaluationState env bounds out names (fuel-(cost+1))
      (steps+BitVec.ofNat 32 (cost+1)) pending hits s' m dynamic := by
    refine ⟨?_,memory,?_,state.pages,state.records,?_⟩
    · simpa only [cacheEq] using post
    · simpa only [outEq,AssemblyPrinter.printedState] using state.nameMemory
    · simpa only [outEq,AssemblyPrinter.printedState] using state.fields
  have encoded : Encodable result := by
    cases result with
    | atom atom => exact valid
    | cell index => exact state.memory.width index valid
  exact ⟨actions,s',w',run,final,encoded,effects⟩
/-- Current record bytes supply PRINT names; the complete Apply19 call returns
the same recursive contract. Only the actual returned pointer must fit the original AX encoding. -/
theorem raw_record_named_source_print_result_bounded (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RawRecordEvaluationInputs env bounds st events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic)
    (fits : PrintResultFits result) :
    RawRecordEvaluationResult env bounds b out after result events (cost+1) ceiling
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
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    st out before arguments first tail environment result events cost print found fuel steps pending hits s m caller w dynamic
    inputs.state inputs.instanceEq enough fits inputs.noMutations outputRoom eventRoom
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=print
  have heapBound : out.data.next≤ceiling.heap := by simpa only [outEq,AssemblyPrinter.printedState] using inputs.heapBound
  have keys : out.world.keys=st.world.keys := by rw [outEq];rfl
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq]
    simp [List.filterMap_map,biosInput,Function.comp_def]
  exact ⟨actions,s',m,w',pending,hits,dynamic,run,state,heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,
    effects.remainingInput inputs.input (by simp only [keys,noInput,List.nil_append])⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_print_result_bounded
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_record_named_source_print_result_bounded
