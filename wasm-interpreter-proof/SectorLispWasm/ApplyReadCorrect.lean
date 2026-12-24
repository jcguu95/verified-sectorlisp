import SectorLispWasm.ApplyReadDispatch
import SectorLispWasm.ReadEvalMemory
import SectorLispWasm.EvaluationEffects

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Initial resources derive the real post-Apply-tick reader entry, including hit16.
The new caller is the actual Apply frame; no post-tick state or run is an input. -/
theorem ReaderInputs.afterApplyReadTick {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {cost : Nat} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32}
    {dynamic : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out (cost+1) s caller m w fuel steps dynamic)
    (f : Frame) (instanceEq : f.inst=env.inst) :
    ReaderInputs env bounds st out cost (scanTickStore env.toScanRuntime s fuel steps)
      f m (hitWorld w 16) (fuel-1) (steps+1) dynamic := by
  have positive : 0<fuel := by have h:=inputs.enough; omega
  refine ⟨inputs.state.afterTick positive,inputs.representation,inputs.scanMemory,
    inputs.scratchCapacity,inputs.limits,inputs.heapSpace,inputs.atomSpace,inputs.queueBound,
    ?_,instanceEq,?_,inputs.valid,?_,?_,?_⟩
  · have enough:=inputs.enough; omega
  · simpa only [ScanInput,hitWorld] using inputs.input
  · simpa only [hitWorld] using inputs.noMutations
  · simpa only [hitWorld] using inputs.outputRoom
  · simpa only [hitWorld] using inputs.eventRoom

/-- Complete actual Apply19 READ23: invocation, tick, every preceding check, both
unconditional field fetches, hit16, native31/all reader children and early return
through both labels to the ORIGINAL caller. Original READ metadata and its finite
source cost are explicit; coherent linkage to all shared source Apply derivations
and initialized metadata remains separate integration work. -/
theorem apply_read_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (arguments first tail environment : Ptr) (found : AssemblyLisp.fetch st.eval arguments=some (first,tail))
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st.eval m) (below : ReaderAtomicBelow st)
    (inputs : ReaderInputs env.toReadRuntime bounds st out (cost+1) s caller m w fuel steps dynamic) :
    ∃ actions s' m' w' dynamic' consumed,
      BrowserRun b actions
        ⟨s,caller,[const32 23,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)],w⟩
        ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      EvaluatorState env out.eval.data.next (fuel-(cost+1)) out.finish (steps+BitVec.ofNat 32 (cost+1))
        (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
      EvalMemory out.eval m' ∧ Encodable value ∧ ReaderAtomicBelow out ∧
      out.eval.atomicFields=st.eval.atomicFields ∧
      ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
      ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
      EvaluationEffects w w' events ∧ ScanInput w' out.eval.world.keys ∧
      ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyReadEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail))
  let rest:=toEList applyAfterRead
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨entryActions,entry⟩:=apply_read_call_prefix env st.eval fuel st.finish steps
    (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w arguments environment first tail state memory positive inputs.instanceEq found
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.read)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.read)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  have childInputs:=inputs.afterApplyReadTick f (by rfl)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 16
    (by change env.inst.funcs[3]?=some env.hitAddress; exact env.hitBinding)
    (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  obtain ⟨childActions,s',m',w',dynamic',consumed,child,final,represented,encoded,protectedDomain,
      atomic,names,pages,growth,sourceEffects,actualEffects,input',frame,bytesFrame⟩:=
    evaluator_read_memory_correct env bounds b source s1 f m (hitWorld w 16) (fuel-1) (steps+1) hits dynamic
      (state.afterTick positive) memory below childInputs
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
  rw [fuelEq,stepsEq] at final
  have childEffects : EvaluationEffects (hitWorld w 16) w' events := by
    rw [sourceEffects.events]; exact EvaluationEffects.ofScan actualEffects
  have effects : EvaluationEffects w w' events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 16).trans childEffects
  exact ⟨_,s',m',w',dynamic',consumed,completed,final,represented,encoded,protectedDomain,atomic,
    names,pages,growth,sourceEffects,effects,input',(reader_tick_frame env.toReadRuntime s fuel steps).trans frame,bytesFrame⟩

/-- Every original finite READ determines its own finite Apply budget. No cost
certificate, recursive execution or future represented state is an input. -/
theorem apply_read_refines (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (readRawState st) out value events) :
    ∃ budget, 0<budget ∧ ∀ (arguments first tail environment : Ptr)
      (_found : AssemblyLisp.fetch st.eval arguments=some (first,tail))
      (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32)
      (dynamic : List (Nat × List X86.Byte)),
      EvaluatorState env st.eval.data.next fuel st.finish steps
        (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits s m →
      EvalMemory st.eval m → ReaderAtomicBelow st →
      ReaderInputs env.toReadRuntime bounds st out budget s caller m w fuel steps dynamic →
      ∃ actions s' m' w' dynamic' consumed,
        BrowserRun b actions
          ⟨s,caller,[const32 23,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)],w⟩
          ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
        EvaluatorState env out.eval.data.next (fuel-budget) out.finish (steps+BitVec.ofNat 32 budget)
          (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
        EvalMemory out.eval m' ∧ Encodable value ∧ ReaderAtomicBelow out ∧
        out.eval.atomicFields=st.eval.atomicFields ∧
        ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
        ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
        EvaluationEffects w w' events ∧ ScanInput w' out.eval.world.keys ∧
        ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  obtain ⟨cost,certificate⟩:=read_cost_exists browserReaderContext source
  refine ⟨cost+1,by omega,?_⟩
  intro arguments first tail environment found s caller m w fuel steps hits dynamic state memory below inputs
  exact apply_read_correct env bounds b certificate arguments first tail environment found
    s caller m w fuel steps hits dynamic state memory below inputs

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ReaderInputs.afterApplyReadTick
#print axioms SectorLisp.WasmBridge.apply_read_correct

#print axioms SectorLisp.WasmBridge.apply_read_refines
