import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyAnonymousControl
import SectorLispWasm.RepairedPairlisEvaluator

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def applyAnonymousBoundFrame (inst : Instance) (address : Nat)
    (arguments environment functionTail parameters extended : Ptr) : Frame :=
  setLocalFrame (applyAnonymousFieldsFrame inst address arguments environment functionTail parameters) 5
    (.int32 (runtimeWord extended))

/-- Save the actual Pairlis result and perform BOTH body-field calls from CURRENT
post-Pairlis memory. The old pre-Pairlis body tail is never used as the body lookup. -/
theorem anonymous_refetch_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (address : Nat) (arguments environment functionTail parameters extended ignored bodyTail body rest : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st functionTail=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch st bodyTail=some (body,rest)) :
    ReduceTrans (s,applyAnonymousFieldsFrame env.inst address arguments environment functionTail parameters,
      [const32 (runtimeWord extended)]++toEList anonymousAfterBinding)
      (s,applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended,
        [const32 (runtimeWord body),const32 (runtimeWord extended),.basic (.call 22),.basic .return_]) := by
  let f:=applyAnonymousFieldsFrame env.inst address arguments environment functionTail parameters
  let f5:=applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended
  have save : ReduceTuple (s,f,[const32 (runtimeWord extended)]++toEList anonymousAfterBinding)
      (s,f5,toEList [.getLocal 3,.call 11,.call 10,.getLocal 5,.call 22,.return_]) :=
    reduce_append (Reduce.setLocal (s:=s) (f:=f) (f':=f5) (i:=5) (v:=.int32 (runtimeWord extended)) rfl
      (by simp [nZeros,applyAnonymousFrame,applyAnonymousFieldsFrame,f,applyAnonymousFieldsFrame,applyAnonymousFrame,setLocalFrame]) rfl)
      (toEList [.getLocal 3,.call 11,.call 10,.getLocal 5,.call 22,.return_])
  have read : ReduceTuple (s,f5,toEList [.getLocal 3,.call 11,.call 10,.getLocal 5,.call 22,.return_])
      (s,f5,[const32 (runtimeWord functionTail),.basic (.call 11),.basic (.call 10),
        .basic (.getLocal 5),.basic (.call 22),.basic .return_]) :=
    reduce_append (Reduce.getLocal (by simp [nZeros,applyAnonymousFrame,applyAnonymousFieldsFrame,f5,applyAnonymousBoundFrame,applyAnonymousFieldsFrame,setLocalFrame]))
      [.basic (.call 11),.basic (.call 10),.basic (.getLocal 5),.basic (.call 22),.basic .return_]
  have fields:=memory.fields state.toReadRuntimeState f5 rfl found
  have bodyFields:=memory.fields state.toReadRuntimeState f5 rfl bodyFound
  have loadExtended : ReduceTuple (s,f5,[const32 (runtimeWord body),.basic (.getLocal 5),.basic (.call 22),.basic .return_])
      (s,f5,[const32 (runtimeWord body),const32 (runtimeWord extended),.basic (.call 22),.basic .return_]) :=
    reduce_context (Reduce.getLocal (by simp [nZeros,applyAnonymousFrame,applyAnonymousFieldsFrame,f5,applyAnonymousBoundFrame,setLocalFrame]))
      [const32 (runtimeWord body)] [.basic (.call 22),.basic .return_] rfl
  exact (((FromMathlib.Relation.ReflTransGen.tail (FromMathlib.Relation.ReflTransGen.tail .refl save) read).trans
    (reduceTrans_append fields.2 [.basic (.call 10),.basic (.getLocal 5),.basic (.call 22),.basic .return_])).trans
    (reduceTrans_append bodyFields.1 [.basic (.getLocal 5),.basic (.call 22),.basic .return_])).tail loadExtended

/-- Actual Apply19/tick/cell check/hit9, all four initial fields, complete Pairlis14
and both CURRENT post-Pairlis fields reach the real Eval22 instruction. All binding
children, allocations, full state/memory and encodings are derived. Only Eval itself
remains a shared source-mutual-induction duty. -/
theorem apply_anonymous_binding (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (out : Lisp.State) (address : Nat)
    (arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body bodyRest : Ptr)
    (cost : Nat) (found : AssemblyLisp.fetch st (.cell address)=some (tag,functionTail))
    (tailFound : AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail))
    (binding : PairlisCost st.data parameters arguments environment out extended cost)
    (current : AssemblyLisp.fetch {st with data:=out} functionTail=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch {st with data:=out} bodyTail=some (body,bodyRest))
    (fuel finish : Nat) (steps cache pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.data.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st m) (names : ReadMemory env.toReadRuntime st.data.heap st.data.next finish dynamic m)
    (pages : ScanMemory bounds m) (layout : cellAddress env.heapLimit≤bounds.scratch)
    (capacity : out.next≤env.heapLimit) (encoded : Encodable environment)
    (enough : 1+cost≤fuel) (instanceEq : caller.inst=env.inst) :
    ∃ actions s' m' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.cell address)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨s',caller,[.local 1 (applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended)
        [.label 1 [] ([.label 0 [] [const32 (runtimeWord body),const32 (runtimeWord extended),
          .basic (.call 22),.basic .return_]]++toEList applyAfterAnonymous)]],w'⟩ ∧
      EvaluatorState env out.next (fuel-(1+cost)) finish (steps+BitVec.ofNat 32 (1+cost)) cache pending
        (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧ EvalMemory {st with data:=out} m' ∧
      Encodable body ∧ Encodable extended ∧ ReadMemory env.toReadRuntime out.heap out.next finish dynamic m' ∧
      ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧
      PairlisStoreFrame s s' ∧ ScanPreserves m m' 65536 := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyAnonymousFrame env.inst address arguments environment
  let f4:=applyAnonymousFieldsFrame env.inst address arguments environment functionTail parameters
  let f5:=applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended
  let rest:=toEList applyAfterAnonymous
  have positive : 0<fuel := by omega
  have cellEncoded:=(memory.fetch_encoded found).1
  obtain ⟨entryActions,entry⟩:=apply_anonymous_call_prefix env st fuel finish steps cache pending
    (BitVec.ofNat 32 bounds.scratch) hits s m caller b w address arguments environment state positive instanceEq cellEncoded
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.anonymous)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.anonymous)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 9
    (by change env.inst.funcs[3]?=some env.hitAddress; exact env.hitBinding)
    (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans
    (anonymous_fields_correct env st (fuel-1) finish (steps+1) cache pending (BitVec.ofNat 32 bounds.scratch)
      hits s1 m address arguments environment tag functionTail parameters savedBodyTail (state.afterTick positive)
      memory found tailFound) b (hitWorld w 9)
  obtain ⟨argumentActions,argumentRun,_⟩:=browser_run_of_reduceTrans
    (anonymous_binding_arguments s1 env.inst address arguments environment functionTail parameters) b (hitWorld w 9)
  obtain ⟨bindingActions,s',m',w',bindingRun,returned,represented,extendedEncoded,names',pages',growth,effects,frame,bytes⟩:=
    evaluator_pairlis_correct env bounds st out parameters arguments environment extended cost binding
      (fuel-1) finish (steps+1) cache pending hits s1 m f4 b (hitWorld w 9) dynamic
      (state.afterTick positive) memory names pages layout capacity encoded (by omega) rfl
  obtain ⟨refetchActions,refetchRun,_⟩:=browser_run_of_reduceTrans
    (anonymous_refetch_correct env {st with data:=out} (fuel-1-cost) finish (steps+1+BitVec.ofNat 32 cost)
      cache pending (BitVec.ofNat 32 bounds.scratch) hits s' m' address arguments environment functionTail parameters
      extended ignored bodyTail body bodyRest returned represented current bodyFound) b w'
  have argumentsRun:=browser_run_trans argumentRun bindingRun
  have fieldsRun:=browser_run_trans (browser_run_append fieldRun (toEList anonymousBinding)) argumentsRun
  have withHit:=browser_run_trans (browser_run_append hit (toEList (anonymousFields++anonymousBinding))) fieldsRun
  have bodyRun : BrowserRun b ((hitActions++(fieldActions++(argumentActions++bindingActions)))++refetchActions)
      ⟨s1,f,toEList EvalCallBody.anonymous,w⟩
      ⟨s',f5,[const32 (runtimeWord body),const32 (runtimeWord extended),.basic (.call 22),.basic .return_],w'⟩ := by
    simpa only [anonymous_body_split,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.append_assoc,appendBrowserConfig,const32,f,f4,f5] using
      browser_run_trans (browser_run_append withHit (toEList anonymousAfterBinding)) refetchRun
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label bodyRun 0 []) rest) 1 []) caller 1
  have completed:=browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped
  have fuelEq : fuel-1-cost=fuel-(1+cost) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (1+cost) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at returned
  have observations : EvaluationEffects w w' [] := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 9).trans effects
  exact ⟨_,s',m',w',completed,returned,represented,(represented.fetch_encoded bodyFound).2.1,extendedEncoded,
    names',pages',growth,observations,(pairlis_tick_frame env.toReadRuntime s fuel steps).trans frame,bytes⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.anonymous_refetch_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_anonymous_binding
