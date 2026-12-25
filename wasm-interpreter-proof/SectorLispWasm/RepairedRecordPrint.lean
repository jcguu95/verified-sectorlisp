import SectorLispWasm.RepairedRecordEvaluationState
import SectorLispWasm.RepairedEvaluationApplyPrint

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- PRINT spelling and physical name bytes follow from current records,
including records established by corrected READ. No spelling oracle is supplied. -/
theorem RecordEvaluationState.printMemory {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RecordEvaluationState env bounds st names fuel steps pending hits s m dynamic) :
    PrintMemory st names.spelling m := by
  have represented : ∀ offset name, names.spelling offset=some name →
      NameStored m offset name ∧ NoNul name ∧ offset+name.length<32768 := by
    intro offset name found
    have member:=record_spelling_member found
    rw [state.records] at member
    exact InternDynamicStored.nameMember state.nameMemory.dynamicNames offset name member
  refine ⟨state.memory.stored,state.memory.domain,state.memory.width,state.memory.address,state.memory.capacity,
    fun offset name found => (represented offset name found).1,
    fun offset name found => (represented offset name found).2.2,?_⟩
  intro offset name found
  have width:=(represented offset name found).2.2
  have capacity:=state.nameMemory.atomMemory
  omega

/-- Complete actual PRINT Apply19/PRINT28 preserves record-coherent state and
ordered I/O. All existing finite host/layout bounds remain explicit. -/
theorem record_apply_print_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st out : AssemblyLisp.EvalState) (names : SourceNames)
    (arguments first tail environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : cost+1≤fuel) (window : st.data.next≤8192)
    (noMutations : w.mutations=[]) (outputRoom : w.output.length+events.length≤262144)
    (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      RecordEvaluationState env bounds out names (fuel-(cost+1))
        (steps+BitVec.ofNat 32 (cost+1)) pending hits s' m dynamic ∧
      Encodable result ∧ EvaluationEffects w w' events := by
  have originalSource:=source
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=source
  obtain ⟨actions,s',w',run,post,memory,effects,frame⟩:=
    apply_print_correct env printer b bindings st out names.spelling m state.memory state.printMemory
      arguments first tail environment result events cost found originalSource fuel names.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller w
      state.runtime instanceEq enough window noMutations outputRoom eventRoom
  have cacheEq : out.cache=st.cache := by rw [outEq];rfl
  have final : RecordEvaluationState env bounds out names (fuel-(cost+1))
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

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.printMemory
#print axioms SectorLisp.WasmBridge.RepairedReader.record_apply_print_correct
