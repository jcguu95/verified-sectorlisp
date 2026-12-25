import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluationApplyRead
import SectorLispWasm.RepairedApplyPrintCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Every represented builtin record supplies actual NUL-terminated name bytes. -/
theorem InternNamesStored.nameMember {m : Memory} {start : Nat} {records : List (Nat × List X86.Byte)}
    (stored : InternNamesStored m start records) : ∀ offset name, (offset,name)∈records →
      NameStored m offset name ∧ NoNul name ∧ offset+name.length<32768 := by
  induction records generalizing start with
  | nil => intro offset name member; simp at member
  | cons record records ih =>
    rcases record with ⟨offset,candidate⟩
    intro symbol name member
    rcases List.mem_cons.mp member with equal | later
    · cases equal; exact stored.names 0 offset candidate rfl
    · exact ih stored.tail symbol name later

/-- Dynamic source records also supply actual name bytes/terminators and width. -/
theorem InternDynamicStored.nameMember {m : Memory} {offset finish : Nat} {records : List (Nat × List X86.Byte)}
    (stored : InternDynamicStored m offset finish records) : ∀ symbol name, (symbol,name)∈records →
      NameStored m symbol name ∧ NoNul name ∧ symbol+name.length<32768 := by
  induction stored with
  | nil => intro symbol name member; simp at member
  | cons offset finish candidate records bytes nonzero atom tail ih =>
    intro symbol name member
    rcases List.mem_cons.mp member with equal | later
    · cases equal; exact ⟨bytes,nonzero,atom⟩
    · exact ih symbol name later

/-- CURRENT common memory/ordered records derive PrintMemory. Only the SOURCE
spelling-to-record correspondence is a certificate; no print memory successor or
callee run is assumed. Initialized/all-node metadata must still supply it. -/
theorem EvaluationState.printMemory {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {fuel finish : Nat} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)} (state : EvaluationState env bounds st fuel finish steps pending hits s m dynamic)
    (names : X86.SymbolNames) (coherent : ∀ offset name, names offset=some name → (offset,name)∈InitialBuiltins.originalRecords++dynamic) :
    PrintMemory st names m := by
  have represented : ∀ offset name, names offset=some name → NameStored m offset name ∧ NoNul name ∧ offset+name.length<32768 := by
    intro offset name found
    exact InternDynamicStored.nameMember state.names.dynamicNames offset name (coherent offset name found)
  refine ⟨state.memory.stored,state.memory.domain,state.memory.width,state.memory.address,state.memory.capacity,
    fun offset name found => (represented offset name found).1,
    fun offset name found => (represented offset name found).2.2,?_⟩
  intro offset name found
  have width:=(represented offset name found).2.2
  have capacity:=state.names.atomMemory
  omega

/-- COMPLETE actual Apply19 PRINT28 under SAME evaluator inputs. PrintMemory is
DERIVED from current common records/source spelling coherence; native caller,
full common state/root encoding/ordered I-O/exact ticks follow from actual PRINT.
Source name metadata and original16-bit heap window are explicit, not assumed runs. -/
theorem evaluation_apply_print (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st out : AssemblyLisp.EvalState) (names : X86.SymbolNames) (arguments first tail environment result : Ptr)
    (events : List X86.BiosEvent) (cost : Nat) (source : PrintBuiltinCost browserPrintContext names st arguments first environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail)) (ceiling : EvaluationCeiling)
    (fuel finish : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds st events (cost+1) ceiling fuel finish steps pending hits s caller m w dynamic)
    (coherent : ∀ offset name, names offset=some name → (offset,name)∈InitialBuiltins.originalRecords++dynamic)
    (window : st.data.next≤8192) :
    EvaluationResult env bounds b out result events (cost+1) ceiling
      (applyCall (.atom 28) arguments environment caller) fuel steps s caller m w := by
  have originalSource:=source
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=source
  have outputSize : (events.filterMap biosOutput).length=events.length := by
    rw [eventEq]
    simp [List.filterMap_map,Function.comp_def,biosOutput]
  have enough : cost+1≤fuel := by have budget:=inputs.enough; omega
  have outputRoom : w.output.length+events.length≤262144 := by
    have room:=inputs.outputRoom
    rw [outputSize] at room
    omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom; omega
  obtain ⟨actions,s',w',run,post,memory,effects,frame⟩:=apply_print_correct env printer b bindings st out names m
    inputs.state.memory (inputs.state.printMemory names coherent) arguments first tail environment result events cost found originalSource
    fuel finish steps (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller w
    inputs.state.runtime inputs.instanceEq enough window inputs.noMutations outputRoom eventRoom
  have cacheEq : out.cache=st.cache := by rw [outEq]; rfl
  have state : EvaluationState env bounds out (fuel-(cost+1)) finish (steps+BitVec.ofNat 32 (cost+1))
      pending hits s' m dynamic := by
    refine ⟨?_,memory,?_,inputs.state.pages,?_⟩
    · simpa only [cacheEq] using post
    · simpa only [outEq,AssemblyPrinter.printedState] using inputs.state.names
    · simpa only [outEq,AssemblyPrinter.printedState] using inputs.state.protectedAtoms
  have encoded : Encodable result := by
    cases result with
    | atom atom => exact valid
    | cell index => exact inputs.state.memory.width index valid
  have heap : out.data.next≤ceiling.heap := by simpa only [outEq,AssemblyPrinter.printedState] using inputs.heapBound
  have sourceTrace:=print_source_trace (print_builtin_cost_erases browserPrintContext names originalSource)
  exact ⟨actions,s',m,w',finish,pending,hits,dynamic,run,state,heap,inputs.atomBound,encoded,Nat.le_refl _,effects,
    effects.remainingInput inputs.input sourceTrace.keys.symm⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.InternNamesStored.nameMember
#print axioms SectorLisp.WasmBridge.RepairedReader.InternDynamicStored.nameMember
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationState.printMemory
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_print
