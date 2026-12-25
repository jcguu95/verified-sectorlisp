import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluatorAllocation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Compose the actual non-NIL Evlis branch, including native17 entry, both child calls,
independently proved alloc12, full caller return and the exact original source cons rule.
Head/tail runs are explicit source-mutual-induction duties; no allocation run or final state
is assumed. The complete mutual theorem must discharge those two child duties. -/
theorem evlis_cons_composition (env : EvaluatorRuntime) (effects : AssemblyLisp.PrimitiveEffects)
    (bounds : ScanBounds) (b : HostBindings)
    (st stHead stTail : AssemblyLisp.EvalState) (s sHead sTail : StoreRecord) (m mTail : Memory)
    (caller : Frame) (w wHead wTail : HostWorld)
    (arguments environment expression savedTail head tail : Ptr)
    (fuel finish tailFuel tailFinish : Nat) (steps cache pending scratch hits tailSteps tailCache tailPending tailHits : I32)
    (headActions tailActions : List BrowserAction) (headEvents tailEvents : List X86.BiosEvent)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail))
    (headSource : AssemblyLisp.Eval effects st expression environment stHead head headEvents)
    (tailSource : AssemblyLisp.Evlis effects stHead savedTail environment stTail tail tailEvents)
    (headRun : BrowserRun b headActions
      ⟨scanTickStore env.toScanRuntime s fuel steps,evlisSavedFrame env.inst arguments environment expression savedTail,
        [const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call 22)],hitWorld w 6⟩
      ⟨sHead,evlisSavedFrame env.inst arguments environment expression savedTail,[const32 (runtimeWord head)],wHead⟩)
    (tailRun : BrowserRun b tailActions
      ⟨sHead,setLocalFrame (evlisSavedFrame env.inst arguments environment expression savedTail) 4 (.int32 (runtimeWord head)),
        [const32 (runtimeWord savedTail),const32 (runtimeWord environment),.basic (.call 17)],wHead⟩
      ⟨sTail,setLocalFrame (evlisSavedFrame env.inst arguments environment expression savedTail) 4 (.int32 (runtimeWord head)),
        [const32 (runtimeWord tail)],wTail⟩)
    (dynamic : List (Nat × List X86.Byte))
    (tailState : EvaluatorState env stTail.data.next tailFuel tailFinish tailSteps tailCache tailPending
      (BitVec.ofNat 32 bounds.scratch) tailHits sTail mTail)
    (tailMemory : EvalMemory stTail mTail)
    (tailNames : ReadMemory env.toReadRuntime stTail.data.heap stTail.data.next tailFinish dynamic mTail)
    (pages : ScanMemory bounds mTail) (tailPositive : 0<tailFuel) (room : stTail.data.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (headEncoded : Encodable head) (tailEncoded : Encodable tail) :
    let h:=tailState.toReadRuntimeState.allocContext pages tailPositive room layout
    AssemblyLisp.Evlis effects st arguments environment (AssemblyLisp.alloc stTail head tail)
      (.cell stTail.data.next) (headEvents++tailEvents) ∧
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 17)],w⟩
      ⟨fullAllocStore sTail mTail stTail.data.next h head tail,caller,[const32 (runtimeWord (.cell stTail.data.next))],wTail⟩ ∧
    EvaluatorState env (AssemblyLisp.alloc stTail head tail).data.next (tailFuel-1) tailFinish (tailSteps+1)
      tailCache tailPending (BitVec.ofNat 32 bounds.scratch) tailHits (fullAllocStore sTail mTail stTail.data.next h head tail)
      (cellMemory (ensuredMemory mTail (allocEnd stTail.data.next)) stTail.data.next head tail) ∧
    EvalMemory (AssemblyLisp.alloc stTail head tail)
      (cellMemory (ensuredMemory mTail (allocEnd stTail.data.next)) stTail.data.next head tail) ∧
    ReadMemory env.toReadRuntime (AssemblyLisp.alloc stTail head tail).data.heap (AssemblyLisp.alloc stTail head tail).data.next
      tailFinish dynamic (cellMemory (ensuredMemory mTail (allocEnd stTail.data.next)) stTail.data.next head tail) ∧
    ScanMemory bounds (cellMemory (ensuredMemory mTail (allocEnd stTail.data.next)) stTail.data.next head tail) ∧
    lengthMem mTail≤lengthMem (cellMemory (ensuredMemory mTail (allocEnd stTail.data.next)) stTail.data.next head tail) ∧
    Encodable (.cell stTail.data.next) := by
  dsimp only
  refine ⟨.cons different found headSource tailSource,?_⟩
  let f:=evlisSavedFrame env.inst arguments environment expression savedTail
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord head))
  let f5:=setLocalFrame f4 5 (.int32 (runtimeWord tail))
  let rest:=toEList (evlisAfterHead.drop 4)
  obtain ⟨entryActions,entry⟩:=evlis_head_call_prefix env st fuel finish steps cache pending scratch hits s m
    caller b w arguments environment expression savedTail state memory positive instanceEq different found
  have code : evlisAfterHead=evlisAfterHead.take 4++evlisAfterHead.drop 4 := rfl
  have preparedHead := evlis_saved_tail_arguments sHead env.inst arguments environment expression savedTail head
  have preparedHeadRest : ReduceTrans (sHead,f,[const32 (runtimeWord head)]++toEList evlisAfterHead)
      (sHead,f4,[const32 (runtimeWord savedTail),const32 (runtimeWord environment),.basic (.call 17)]++rest) := by
    rw [code]
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,f,f4,rest] using
      reduceTrans_append preparedHead rest
  obtain ⟨prepareActions,prepareRun,_⟩:=browser_run_of_reduceTrans preparedHeadRest b wHead
  have headThrough:=browser_run_trans (browser_run_append headRun (toEList evlisAfterHead)) prepareRun
  have children:=browser_run_trans headThrough (browser_run_append tailRun rest)
  have savedHead : f4.locs[4]?=some (.int32 (runtimeWord head)) := by simp [f4,f,setLocalFrame,evlisSavedFrame]
  have locals : 5<f4.locs.length := by simp [f4,f,setLocalFrame,evlisSavedFrame]
  have preparedTail:=evlis_allocation_arguments sTail f4 (runtimeWord head) (runtimeWord tail) savedHead locals
  obtain ⟨tailPrepareActions,tailPrepare,_⟩:=browser_run_of_reduceTrans preparedTail b wTail
  obtain ⟨allocActions,alloc,stateFinal,memoryFinal,namesFinal,pagesFinal,growth,encoded⟩:=evaluator_alloc_correct
    env bounds b stTail tailFuel tailFinish tailSteps tailCache tailPending tailHits sTail mTail f5 wTail dynamic
    head tail tailState tailMemory tailNames pages tailPositive room layout
    (by simp [f5,f4,f,setLocalFrame,evlisSavedFrame]) headEncoded tailEncoded
  have body:=browser_run_trans children (browser_run_trans tailPrepare alloc)
  have returned:=browser_native_return b (scanTickStore env.toScanRuntime s fuel steps) _ caller f f5
    (hitWorld w 6) wTail _ _ (runtimeWord (.cell stTail.data.next)) body
  exact ⟨_,browser_run_trans entry returned,stateFinal,memoryFinal,namesFinal,pagesFinal,growth,encoded⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_cons_composition
