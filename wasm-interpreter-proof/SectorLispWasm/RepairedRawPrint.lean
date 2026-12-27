import SectorLispWasm.RepairedRawEvaluationState
import SectorLispWasm.RepairedEvaluationApplyPrint

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- PRINT spelling and physical name bytes follow from current records,
including records established by corrected READ. No spelling oracle is supplied. -/
theorem RawRecordEvaluationState.printMemory {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic) :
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

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.printMemory
