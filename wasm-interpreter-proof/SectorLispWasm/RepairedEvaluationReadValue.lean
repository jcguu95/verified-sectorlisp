import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPendingAny
import SectorLispWasm.RepairedReadEvalMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- CURRENT common inputs derive every reader-body input after the ACTUAL pending
reset, including resources/host room. Source records and final ceilings are pure
metadata/capacity certificates, never a machine successor or body execution oracle. -/
theorem EvaluationInputs.readerAfterReset {env : EvaluatorRuntime} {bounds : ScanBounds}
    {reader out : AssemblyReader.ReaderState} {events : List X86.BiosEvent} {cost fuel : Nat}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller f : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs env bounds reader.eval events cost ceiling fuel reader.finish steps pending hits s caller m w dynamic)
    (records : reader.records=InitialBuiltins.originalRecords++dynamic) (heapBound : out.eval.data.next≤ceiling.heap)
    (atomBound : out.finish≤ceiling.atoms) (same : f.inst=env.inst) :
    ReaderInputs env.toReadRuntime bounds (readRawState reader) out cost
      (readResetStore env.toReadRuntime s pending (extendedByte (readRawState reader).pending))
      f m w fuel steps dynamic := by
  refine ⟨inputs.state.runtime.toReadRuntimeState.afterPendingReset,⟨records,inputs.state.names⟩,
    inputs.state.pages,inputs.limits,Nat.le_trans heapBound inputs.heapSpace,
    Nat.le_trans atomBound inputs.atomSpace,inputs.queueBound,inputs.enough,same,inputs.input,inputs.valid,
    inputs.noMutations,?_,?_⟩
  · dsimp only [readRawState]
    have room:=inputs.outputRoom; omega
  · dsimp only [readRawState]
    have room:=inputs.eventRoom; omega

/-- COMPLETE actual native31 from the SAME evaluator inputs and ANY 32-bit old
pending. Its prefix resets pending ONCE; all actual reader-body children and
original caller return are constructed. Full common state/heap/names/atoms/pages/
encoding/exact ticks/ordered I-O/remaining input follow, with SOURCE record and
capacity coherence explicit. No future machine state or recursive run is assumed. -/
theorem evaluation_read_value (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState reader) out value events cost)
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds reader.eval events cost ceiling fuel reader.finish steps pending hits s caller m w dynamic)
    (records : reader.records=InitialBuiltins.originalRecords++dynamic) (heapBound : out.eval.data.next≤ceiling.heap)
    (atomBound : out.finish≤ceiling.atoms) :
    EvaluationResult env bounds b out.eval value events cost ceiling [.basic (.call 31)] fuel steps s caller m w := by
  let raw:=extendedByte (readRawState reader).pending
  let reset:=readResetStore env.toReadRuntime s pending raw
  let f:=readValueFrame env.toReadRuntime
  have readerInputs:=inputs.readerAfterReset records heapBound atomBound (f:=f) rfl
  have resetState : EvaluationState env bounds reader.eval fuel reader.finish steps raw hits reset m dynamic :=
    inputs.state.afterPendingReset
  obtain ⟨bodyActions,s',m',w',dynamic',consumed,body,result,names,pages,growth,sourceEffects,
      effects,input',frame,bytes⟩:=read_value_body_cost_simulation env.toReadRuntime bounds b source
      reset f m w fuel steps dynamic readerInputs
  have rawSource : ReadCost browserReaderContext (readRawState (readRawState reader)) out value events cost := by
    simpa only [readRawState] using source
  obtain ⟨heap,encoded,atomic⟩:=readerInputs.afterReadHeap inputs.state.memory rawSource names growth
  have below : ReaderAtomicBelow (readRawState reader) := inputs.state.protectedAtoms
  have memory:=inputs.state.memory.afterRead below heap atomic bytes growth
  have protectedDomain:=below.afterRead atomic sourceEffects.frontier
  have finalState : EvaluationState env bounds out.eval (fuel-cost) out.finish (steps+BitVec.ofNat 32 cost)
      (extendedByte out.pending) hits s' m' dynamic' :=
    ⟨resetState.runtime.afterRead result frame,memory,names.memory,pages,protectedDomain⟩
  have entered:=read_value_reset_any_entry env.toReadRuntime reader s caller m fuel steps bounds.scratch pending
    inputs.state.runtime.toReadRuntimeState inputs.instanceEq
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans entered b w
  have returned:=browser_native_return b reset s' caller f f w w' bodyActions
    (toEList [.const (.int32 0),.call 26,.call 29]) (runtimeWord value) body
  have actualEffects:=EvaluationEffects.ofScan effects
  exact ⟨_,s',m',w',out.finish,extendedByte out.pending,hits,dynamic',browser_run_trans entry returned,
    finalState,heapBound,atomBound,encoded,growth,by rw [sourceEffects.events]; exact actualEffects,input'⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationInputs.readerAfterReset
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_read_value
