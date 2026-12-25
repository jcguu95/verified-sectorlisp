import SectorLispWasm.RepairedEvaluatorAllocation
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyEqCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Read both saved source fields for the actual alloc12 call, retaining explicit return. -/
theorem apply_cons_arguments (s : StoreRecord) (f : Frame) (first second : Ptr)
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)))
    (savedSecond : f.locs[8]?=some (.int32 (runtimeWord second))) :
    ReduceTrans (s,f,toEList [.getLocal 6,.getLocal 8,.call 12,.return_])
      (s,f,[const32 (runtimeWord first),const32 (runtimeWord second),.basic (.call 12),.basic .return_]) := by
  have firstRead : ReduceTuple (s,f,toEList [.getLocal 6,.getLocal 8,.call 12,.return_])
      (s,f,[const32 (runtimeWord first),.basic (.getLocal 8),.basic (.call 12),.basic .return_]) :=
    reduce_append (Reduce.getLocal savedFirst) [.basic (.getLocal 8),.basic (.call 12),.basic .return_]
  have secondRead : ReduceTuple
      (s,f,[const32 (runtimeWord first),.basic (.getLocal 8),.basic (.call 12),.basic .return_])
      (s,f,[const32 (runtimeWord first),const32 (runtimeWord second),.basic (.call 12),.basic .return_]) :=
    reduce_context (Reduce.getLocal savedSecond) [const32 (runtimeWord first)] [.basic (.call 12),.basic .return_] rfl
  exact .tail (.tail .refl firstRead) secondRead

/-- Complete actual Apply19 CONS: both argument fetches and all preceding checks,
native entry/tick, hit12, real alloc12/memory growth/stores and both return labels.
The independently proved allocator supplies every postcondition and actual run.
Original heap/result, reader/evaluator globals, names/pages and exact two ticks are retained. -/
theorem apply_cons_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (semantic : AssemblyLisp.EvalState) (fuel finish : Nat) (steps cache pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory semantic m)
    (names : ReadMemory env.toReadRuntime semantic.data.heap semantic.data.next finish dynamic m)
    (pages : ScanMemory bounds m) (enough : 2≤fuel) (room : semantic.data.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch semantic rest=some (second,tail)) :
    ∃ actions s', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨s',caller,[const32 (runtimeWord (.cell semantic.data.next))],hitWorld w 12⟩ ∧
      EvaluatorState env (AssemblyLisp.alloc semantic first second).data.next (fuel-2) finish (steps+2) cache pending
        (BitVec.ofNat 32 bounds.scratch) hits s'
        (cellMemory (ensuredMemory m (allocEnd semantic.data.next)) semantic.data.next first second) ∧
      EvalMemory (AssemblyLisp.alloc semantic first second)
        (cellMemory (ensuredMemory m (allocEnd semantic.data.next)) semantic.data.next first second) ∧
      ReadMemory env.toReadRuntime (AssemblyLisp.alloc semantic first second).data.heap
        (AssemblyLisp.alloc semantic first second).data.next finish dynamic
        (cellMemory (ensuredMemory m (allocEnd semantic.data.next)) semantic.data.next first second) ∧
      ScanMemory bounds (cellMemory (ensuredMemory m (allocEnd semantic.data.next)) semantic.data.next first second) ∧
      lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd semantic.data.next)) semantic.data.next first second) ∧
      Encodable (.cell semantic.data.next) ∧ EvaluationEffects w (hitWorld w 12) [] := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyLateFrame env.inst symbol arguments environment first rest second
  let after:=toEList (EvalCallBody.apply.drop 45)
  have positive : 0<fuel := by omega
  have positive1 : 0<fuel-1 := by omega
  let h:=(state.afterTick positive).toReadRuntimeState.allocContext pages positive1 room layout
  let s2:=fullAllocStore s1 m semantic.data.next h first second
  have entered:=apply_late_call_prefix env semantic fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch)
    hits s m caller symbol .cons arguments environment first rest second tail state memory positive instanceEq kind
    (.inl rfl) found secondFound
  have function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by
    simp only [f,applyLateFrame,setLocalFrame_other _ 8 0 _ (by decide),applyLowFieldsFrame,
      setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]
    simp [applyLowEntryFrame]
  have selected:=apply_cons_select s1 f symbol function kind
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.cons)]++after)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.cons)]++after)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) after) 1)
  obtain ⟨hitActions,hitRun⟩:=browser_hit_call b s1 f w env.hitAddress 12
    env.hitBinding (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)) := by
    simp [f,applyLateFrame,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have savedSecond : f.locs[8]?=some (.int32 (runtimeWord second)) := by
    simp [f,applyLateFrame,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have argumentsRun:=apply_cons_arguments s1 f first second savedFirst savedSecond
  obtain ⟨argumentActions,argumentRun,_⟩:=browser_run_of_reduceTrans argumentsRun b (hitWorld w 12)
  obtain ⟨allocActions,allocRun,final,represented,namesFinal,pagesFinal,growth,encoded⟩:=evaluator_alloc_correct
    env bounds b semantic (fuel-1) finish (steps+1) cache pending hits s1 m f (hitWorld w 12) dynamic first second
    (state.afterTick positive) memory names pages positive1 room layout rfl
    (memory.fetch_encoded found).2.1 (memory.fetch_encoded secondFound).2.1
  have body := browser_run_trans
    (browser_run_trans (browser_run_append hitRun (toEList [.getLocal 6,.getLocal 8,.call 12,.return_])) argumentRun)
    (browser_run_append allocRun [.basic .return_])
  have body' : BrowserRun b ((hitActions++argumentActions)++allocActions)
      ⟨s1,f,toEList EvalCallBody.cons,w⟩
      ⟨s2,f,[const32 (runtimeWord (.cell semantic.data.next)),.basic .return_],hitWorld w 12⟩ := by
    simpa only [EvalCallBody.cons,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld,s2,h] using body
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body' 0 []) after) 1 []) caller 1
  have completed:=BrowserRun.tail (browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped)
    (.internal (copy_atom_return s2 caller f (runtimeWord (.cell semantic.data.next)) after))
  have fuelEq : fuel-1-1=fuel-2 := by omega
  have stepsEq : steps+1+1=steps+(2:I32) := by rw [BitVec.add_assoc]; rfl
  rw [fuelEq,stepsEq] at final
  exact ⟨_,_,completed,final,represented,namesFinal,pagesFinal,growth,encoded,EvaluationEffects.hit w 12⟩

/-- These exact original fetches construct the original allocation/result Apply rule. -/
theorem apply_cons_source (effects : AssemblyLisp.PrimitiveEffects) {semantic : AssemblyLisp.EvalState}
    {symbol : Nat} {arguments environment first rest second tail : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch semantic rest=some (second,tail)) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment (AssemblyLisp.alloc semantic first second)
      (.cell semantic.data.next) [] := .cons kind found secondFound

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cons_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cons_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cons_source
