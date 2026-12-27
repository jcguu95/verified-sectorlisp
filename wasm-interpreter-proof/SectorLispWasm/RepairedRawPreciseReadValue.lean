import SectorLispWasm.RepairedReadPreciseHeapMemory
import SectorLispWasm.RepairedReadPreciseValueResetCorrect
import SectorLispWasm.RepairedRawEvaluationState
import SectorLispWasm.RepairedReadPendingAny
import SectorLispWasm.RepairedReadEvalMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Full native31 resets arbitrary pending exactly once and returns the decoder-admitted
raw-record state. All reader body executions and memory facts are derived;
only the existing initial representation and finite resource/host duties are inputs. -/
theorem raw_precise_read_value_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader parsed : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState reader) parsed value events cost)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds reader.eval (SourceNames.ofReader reader)
      fuel steps pending hits s m dynamic)
    (limits : ReadLimits env.toReadRuntime bounds)
    (heapSpace : parsed.eval.data.next≤env.heapLimit) (atomSpace : parsed.finish≤env.atomLimit)
    (queueBound : reader.eval.world.keys.length≤bounds.maxToken)
    (enough : cost≤fuel) (instanceEq : caller.inst=env.inst)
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
        {parsed.eval with atomicFields:=rawFields (recordByte parsed.records)}
        (SourceNames.ofReader parsed) (fuel-cost)
        (steps+BitVec.ofNat 32 cost) (extendedByte parsed.pending) hits s' m' dynamic' ∧
      Encodable value ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
      ScanInput w' parsed.eval.world.keys := by
  let raw:=extendedByte (readRawState reader).pending
  let reset:=readResetStore env.toReadRuntime s pending raw
  let f:=readValueFrame env.toReadRuntime
  have readerInputs : PreciseReaderInputs env.toReadRuntime bounds (readRawState reader) parsed cost
      reset f m w fuel steps dynamic :=
    ⟨state.runtime.toReadRuntimeState.afterPendingReset,⟨state.records,state.nameMemory⟩,
      state.pages,limits,heapSpace,atomSpace,queueBound,enough,rfl,input,valid,
      noMutations,by dsimp only [readRawState]; omega,by dsimp only [readRawState]; omega⟩
  obtain ⟨bodyActions,s',m',w',dynamic',consumed,body,result,names,pages,growth,sourceEffects,
      effects,input',frame,bytes⟩:=read_precise_value_body_cost_simulation env.toReadRuntime bounds b source
      reset f m w fuel steps dynamic readerInputs
  have rawSource : ReadCost browserReaderContext (readRawState (readRawState reader))
      parsed value events cost := by simpa only [readRawState] using source
  obtain ⟨heap,encoded,atomic⟩:=readerInputs.afterReadHeap state.memory rawSource names growth
  have final : RawRecordEvaluationState env bounds
      {parsed.eval with atomicFields:=rawFields (recordByte parsed.records)}
      (SourceNames.ofReader parsed) (fuel-cost)
      (steps+BitVec.ofNat 32 cost) (extendedByte parsed.pending)
      hits s' m' dynamic' :=
    ⟨state.runtime.afterPendingReset.afterRead result frame,names.raw_eval_memory heap,
      names.memory,pages,names.records,rfl⟩
  have entered:=read_value_reset_any_entry env.toReadRuntime reader s caller m fuel steps bounds.scratch pending
    state.runtime.toReadRuntimeState instanceEq
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans entered b w
  have returned:=browser_native_return b reset s' caller f f w w' bodyActions
    (toEList [.const (.int32 0),.call 26,.call 29]) (runtimeWord value) body
  have actualEffects:=EvaluationEffects.ofScan effects
  exact ⟨_,s',m',w',dynamic',browser_run_trans entry returned,final,encoded,growth,
    by rw [sourceEffects.events];exact actualEffects,input'⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_precise_read_value_correct
