import SectorLispWasm.RepairedRawReadValue
import SectorLispWasm.RepairedRawPrimitives
import SectorLispWasm.RepairedApplyReadDispatch

import SectorLispWasm.RepairedRawPrimitiveCost

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The same finite parser cost returns the explicit refreshed raw-field boundary. -/
theorem raw_read_fields_value_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadRawFieldsCost browserReaderContext (readRawState reader) out value events cost)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds reader.eval (SourceNames.ofReader reader)
      fuel steps pending hits s m dynamic)
    (limits : ReadLimits env.toReadRuntime bounds)
    (heapSpace : out.eval.data.next≤env.heapLimit) (atomSpace : out.finish≤env.atomLimit)
    (queueBound : reader.eval.world.keys.length≤bounds.maxToken)
    (enough : reader.eval.world.keys.length+cost≤fuel) (instanceEq : caller.inst=env.inst)
    (input : ScanInput w reader.eval.world.keys)
    (valid : ∀ key∈reader.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127)
    (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(events.filterMap biosOutput).length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : w.events.length+events.length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ∃ actions s' m' w' dynamic', BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
      ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      RawRecordEvaluationState env bounds
        out.eval
        (SourceNames.ofReader out) (fuel-cost)
        (steps+BitVec.ofNat 32 cost) (extendedByte out.pending) hits s' m' dynamic' ∧
      Encodable value ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
      ScanInput w' out.eval.world.keys := by
  obtain ⟨parsed,read,rfl⟩:=source
  simpa only [refreshRawFields,SourceNames.ofReader] using
    raw_read_value_correct env bounds b read fuel steps pending hits s m caller w dynamic state limits
      heapSpace atomSpace queueBound enough instanceEq input valid noMutations outputRoom eventRoom


/-- Full actual READ Apply19: tick, dispatch, argument fields, hit16, native31,
one pending reset, complete body and both returns. Corrected fields and records
are retained; no child run or legacy protected-field condition is a premise. -/
theorem raw_apply_read_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadRawFieldsCost browserReaderContext (readRawState reader) out value events cost)
    (arguments first tail environment : Ptr) (found : AssemblyLisp.fetch reader.eval arguments=some (first,tail))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds reader.eval (SourceNames.ofReader reader)
      fuel steps pending hits s m dynamic)
    (limits : ReadLimits env.toReadRuntime bounds)
    (heapSpace : out.eval.data.next≤env.heapLimit) (atomSpace : out.finish≤env.atomLimit)
    (queueBound : reader.eval.world.keys.length≤bounds.maxToken)
    (enough : reader.eval.world.keys.length+(cost+1)≤fuel) (instanceEq : caller.inst=env.inst)
    (input : ScanInput w reader.eval.world.keys)
    (valid : ∀ key∈reader.eval.world.keys, key.scan=0 ∧ key.ascii.toNat≤127)
    (noMutations : w.mutations=[])
    (outputRoom : (hitWorld w 16).output.length+(events.filterMap biosOutput).length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : (hitWorld w 16).events.length+events.length+
      (reader.eval.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ∃ actions s' m' w' dynamic', BrowserRun b actions
      ⟨s,caller,applyCall (.atom 23) arguments environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      RawRecordEvaluationState env bounds out.eval (SourceNames.ofReader out) (fuel-(cost+1))
        (steps+BitVec.ofNat 32 (cost+1)) (extendedByte out.pending) hits s' m' dynamic' ∧
      Encodable value ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
      ScanInput w' out.eval.world.keys := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyReadEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail))
  let rest:=toEList applyAfterRead
  have positive : 0<fuel := by omega
  obtain ⟨entryActions,entry⟩:=apply_read_call_prefix env reader.eval fuel reader.finish steps
    (BitVec.ofNat 32 reader.eval.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w arguments environment first tail state.runtime state.memory positive instanceEq found
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.read)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.read)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  have tickState:=state.afterTick positive
  obtain ⟨childActions,s',m',w',dynamic',child,finalState,encoded,growth,effects,input'⟩:=
    raw_read_fields_value_correct env bounds b source (fuel-1) (steps+1) pending hits
      s1 m f (hitWorld w 16) dynamic tickState limits heapSpace atomSpace queueBound
      (by omega) rfl ((EvaluationEffects.hit w 16).remainingInput input (by simp)) valid
      (by simpa only [hitWorld] using noMutations) outputRoom eventRoom
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 16
    env.hitBinding (by rw [tickState.runtime.funcs];exact env.hitClosure)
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
    congr 2;omega
  rw [fuelEq,stepsEq] at finalState
  have actualEffects : EvaluationEffects w w' events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 16).trans effects
  exact ⟨_,s',m',w',dynamic',completed,finalState,encoded,growth,actualEffects,input'⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_read_correct

#print axioms SectorLisp.WasmBridge.RepairedReader.raw_read_fields_value_correct
