import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedPairlisCorrect
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.EvaluationEffects

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual Pairlis preserves every old atomic halfword; its source changes only data.
The represented new heap and physical byte frame are proved by the complete simulation. -/
theorem EvalMemory.afterPairlis {st : AssemblyLisp.EvalState} {out : Lisp.State} {m m' : Memory}
    (memory : EvalMemory st m) (heap : AssocMemory out.heap out.next m')
    (bytes : ScanPreserves m m' 65536) (growth : lengthMem m≤lengthMem m') :
    EvalMemory {st with data:=out} m' := by
  refine ⟨heap,Nat.le_trans memory.atomMemory growth,?_⟩
  intro symbol p q found
  obtain ⟨room,hp,hq,head,tail⟩:=memory.atoms symbol p q found
  refine ⟨room,hp,hq,?_,?_⟩
  · unfold halfAt
    rw [bytes symbol (by omega),bytes (symbol+1) (by omega)]
    exact head
  · unfold halfAt
    rw [bytes (symbol+2) (by omega),bytes (symbol+2+1) (by omega)]
    exact tail

/-- The concrete Pairlis frame supplies the two evaluator-specific globals. -/
theorem EvaluatorState.afterPairlis {env : EvaluatorRuntime} {count count' fuel fuel' finish : Nat}
    {steps steps' cache pending scratch hits : I32} {s s' : StoreRecord} {m m' : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (result : ReadRuntimeState env.toReadRuntime count' fuel' finish steps' cache pending scratch s' m')
    (frame : PairlisStoreFrame s s') :
    EvaluatorState env count' fuel' finish steps' cache pending scratch hits s' m' := by
  refine ⟨result,?_,?_⟩
  · rw [frame 0 (by decide) (by decide) (by decide)]; exact state.initialLookup
  · rw [frame 11 (by decide) (by decide) (by decide)]; exact state.dynamicLookup

/-- All original finite Pairlis branches return an encoded environment. Fresh cell
encoding follows from the final represented heap and source allocation growth. -/
theorem pairlis_result_encoded {st out : Lisp.State} {parameters arguments environment result : Ptr}
    {cost : Nat} (source : PairlisCost st parameters arguments environment out result cost)
    {m : Memory} (memory : AssocMemory out.heap out.next m) (encoded : Encodable environment) :
    Encodable result := by
  induction source with
  | nil => exact encoded
  | @binding st out parameters arguments environment p ps q qs result cost hp hq child ih =>
    apply ih memory
    have growth:=(pairlis_cost_bounds child).2
    have before : st.next+1<out.next := by dsimp only [Lisp.alloc] at growth; omega
    exact memory.width (st.next+1) before

/-- Complete native14 with every allocation/recursive child, full evaluator state,
full EvalMemory, encoded extended environment, ordered names/pages and no source I/O.
No successor, child run or post-state invariant is an input. -/
theorem evaluator_pairlis_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (out : Lisp.State) (parameters arguments environment result : Ptr) (cost : Nat)
    (source : PairlisCost st.data parameters arguments environment out result cost)
    (fuel finish : Nat) (steps cache pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.data.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st m) (names : ReadMemory env.toReadRuntime st.data.heap st.data.next finish dynamic m)
    (pages : ScanMemory bounds m) (layout : cellAddress env.heapLimit≤bounds.scratch)
    (capacity : out.next≤env.heapLimit) (encoded : Encodable environment)
    (enough : cost≤fuel) (instanceEq : caller.inst=env.inst) :
    ∃ actions s' m' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 14)],w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      EvaluatorState env out.next (fuel-cost) finish (steps+BitVec.ofNat 32 cost) cache pending
        (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧ EvalMemory {st with data:=out} m' ∧
      Encodable result ∧ ReadMemory env.toReadRuntime out.heap out.next finish dynamic m' ∧
      ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧
      PairlisStoreFrame s s' ∧ ScanPreserves m m' 65536 := by
  obtain ⟨actions,s',m',w',run,returned,heap,names',pages',growth,effects,frame,bytes⟩:=
    (pairlis_cost_simulation env.toAssocRuntime bounds source) fuel finish steps cache pending s m caller b w dynamic
      state.toReadRuntimeState memory.toAssocMemory names pages layout capacity encoded enough instanceEq
  exact ⟨actions,s',m',w',run,state.afterPairlis returned frame,memory.afterPairlis heap bytes growth,
    pairlis_result_encoded source heap encoded,names',pages',growth,EvaluationEffects.ofScan effects,frame,bytes⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.afterPairlis
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterPairlis
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_result_encoded
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_pairlis_correct
