import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedNamedEvaluation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- COMPLETE Apply19 READ23 under the SAME evaluator inputs and ANY I32 old
pending. Actual tick/dispatch/fields/hit16/native31/reset/body/return labels are
constructed; no callee IH remains. SOURCE reader records and final capacity
certificates are explicit, awaiting all-node initialized metadata coherence. -/
theorem evaluation_apply_read_named (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState reader) out value events cost)
    (arguments first tail environment : Ptr) (found : AssemblyLisp.fetch reader.eval arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds reader.eval events (cost+1) ceiling fuel reader.finish steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env bounds reader.eval (.ofReader reader) fuel steps pending hits s m dynamic) (heapBound : out.eval.data.next≤ceiling.heap)
    (atomBound : out.finish≤ceiling.atoms) :
    NamedEvaluationResult env bounds b out.eval (.ofReader out) value events (cost+1) ceiling
      (applyCall (.atom 23) arguments environment caller) fuel steps s caller m w := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyReadEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail))
  let rest:=toEList applyAfterRead
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨entryActions,entry⟩:=apply_read_call_prefix env reader.eval fuel reader.finish steps
    (BitVec.ofNat 32 reader.eval.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w arguments environment first tail inputs.state.runtime inputs.state.memory positive inputs.instanceEq found
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.read)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.read)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  have tickState:=inputs.state.afterTick positive
  have childInputs:=inputs.afterSilent (by simpa using tickState) (EvaluationEffects.hit w 16)
    (used:=1) (childCost:=cost) (by omega) (childCaller:=f) rfl
  obtain ⟨childActions,s',m',w',pending',hits',dynamic',child,finalState,heap,atoms,
      encoded,growth,effects,input'⟩:=evaluation_read_value_named env bounds b source ceiling (fuel-1) (steps+1) pending hits
        s1 m f (hitWorld w 16) dynamic childInputs ⟨by simpa only [s1,SourceNames.ofReader] using tickState,named.records⟩ heapBound atomBound
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 16
    env.hitBinding (by rw [tickState.runtime.funcs]; exact env.hitClosure)
  have bodyPrefix:=browser_run_trans (browser_run_append hit [.basic (.call 31)]) child
  have body : BrowserRun b (hitActions++childActions) ⟨s1,f,toEList EvalCallBody.read,w⟩
      ⟨s',f,[const32 (runtimeWord value),.basic .return_],w'⟩ := by
    simpa only [EvalCallBody.read,toEList,List.map_cons,List.map_nil,const32,appendBrowserConfig,
      List.nil_append,List.cons_append,List.append_assoc] using browser_run_append bodyPrefix [.basic .return_]
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have completed:=BrowserRun.tail
    (browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped)
    (.internal (copy_atom_return s' caller f (runtimeWord value) rest))
  have fuelEq : fuel-1-cost=fuel-(cost+1) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (cost+1) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
    congr 2; omega
  rw [fuelEq,stepsEq] at finalState
  have actualEffects : EvaluationEffects w w' events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 16).trans effects
  exact ⟨_,s',m',w',pending',hits',dynamic',completed,finalState,heap,atoms,encoded,growth,actualEffects,input'⟩


end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_read_named
