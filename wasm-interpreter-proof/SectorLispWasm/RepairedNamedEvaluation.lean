import SectorLispWasm.RepairedEvaluationReadValue
import SectorLispWasm.RepairedEvaluationApplyPrint
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.ReadNameExtension

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- CURRENT represented state with SOURCE name records/frontier. This refines
EvaluationState with current metadata, never a future execution/correctness oracle. -/
structure NamedEvaluationState (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (metadata : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (dynamic : List (Nat × List X86.Byte)) : Prop where
  state : EvaluationState env bounds st fuel metadata.finish steps pending hits s m dynamic
  records : metadata.records=InitialBuiltins.originalRecords++dynamic

/-- PRINT memory follows from the SOURCE metadata already held in current state.
No extra per-call spelling/record or future-memory assumption is needed. -/
theorem NamedEvaluationState.printMemory {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {metadata : SourceNames} {fuel : Nat} {steps pending hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (named : NamedEvaluationState env bounds st metadata fuel steps pending hits s m dynamic) :
    PrintMemory st metadata.spelling m := by
  apply named.state.printMemory metadata.spelling
  intro offset name found
  rw [←named.records]
  exact record_spelling_member found

/-- Actual tick retains the same SOURCE metadata as well as full common state. -/
theorem NamedEvaluationState.afterTick {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {metadata : SourceNames} {fuel : Nat} {steps pending hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (named : NamedEvaluationState env bounds st metadata fuel steps pending hits s m dynamic) (positive : 0<fuel) :
    NamedEvaluationState env bounds st metadata (fuel-1) (steps+1) pending hits
      (scanTickStore env.toScanRuntime s fuel steps) m dynamic :=
  ⟨named.state.afterTick positive,named.records⟩

/-- Actual pending8 reset retains SOURCE records/frontier and full common state. -/
theorem NamedEvaluationState.afterPendingReset {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {metadata : SourceNames} {fuel : Nat} {steps pending raw hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (named : NamedEvaluationState env bounds st metadata fuel steps pending hits s m dynamic) :
    NamedEvaluationState env bounds st metadata fuel steps raw hits
      (readResetStore env.toReadRuntime s pending raw) m dynamic :=
  ⟨named.state.afterPendingReset,named.records⟩

/-- The SAME actual caller result additionally retains SOURCE name metadata. -/
def NamedEvaluationResult (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (out : AssemblyLisp.EvalState) (metadata : SourceNames) (result : Ptr) (events : List X86.BiosEvent)
    (cost : Nat) (ceiling : EvaluationCeiling) (code : List AdministrativeInstruction)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actions s' m' w' pending' hits' dynamic',
    BrowserRun b actions ⟨s,caller,code,w⟩ ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
    NamedEvaluationState env bounds out metadata (fuel-cost) (steps+BitVec.ofNat 32 cost)
      pending' hits' s' m' dynamic' ∧ out.data.next≤ceiling.heap ∧ metadata.finish≤ceiling.atoms ∧ Encodable result ∧
    lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧ ScanInput w' out.world.keys

/-- Metadata refinement erases to the established common evaluator postcondition. -/
theorem NamedEvaluationResult.erases {env : EvaluatorRuntime} {bounds : ScanBounds} {b : HostBindings}
    {out : AssemblyLisp.EvalState} {metadata : SourceNames} {result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {ceiling : EvaluationCeiling} {code : List AdministrativeInstruction}
    {fuel : Nat} {steps : I32} {s : StoreRecord} {caller : Frame} {m : Memory} {w : HostWorld}
    (named : NamedEvaluationResult env bounds b out metadata result events cost ceiling code fuel steps s caller m w) :
    EvaluationResult env bounds b out result events cost ceiling code fuel steps s caller m w := by
  obtain ⟨actions,s',m',w',pending,hits,dynamic,run,state,heap,atoms,encoded,growth,effects,input⟩:=named
  exact ⟨actions,s',m',w',metadata.finish,pending,hits,dynamic,run,state.state,heap,atoms,encoded,growth,effects,input⟩

/-- COMPLETE actual native31 from the SAME evaluator inputs and ANY 32-bit old
pending. Its prefix resets pending ONCE; all actual reader-body children and
original caller return are constructed. Full common state/heap/names/atoms/pages/
encoding/exact ticks/ordered I-O/remaining input follow, with SOURCE record and
capacity coherence explicit. No future machine state or recursive run is assumed. -/
theorem evaluation_read_value_named (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {reader out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState reader) out value events cost)
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds reader.eval events cost ceiling fuel reader.finish steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env bounds reader.eval (.ofReader reader) fuel steps pending hits s m dynamic) (heapBound : out.eval.data.next≤ceiling.heap)
    (atomBound : out.finish≤ceiling.atoms) :
    NamedEvaluationResult env bounds b out.eval (.ofReader out) value events cost ceiling [.basic (.call 31)] fuel steps s caller m w := by
  let raw:=extendedByte (readRawState reader).pending
  let reset:=readResetStore env.toReadRuntime s pending raw
  let f:=readValueFrame env.toReadRuntime
  have readerInputs:=inputs.readerAfterReset named.records heapBound atomBound (f:=f) rfl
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
  exact ⟨_,s',m',w',extendedByte out.pending,hits,dynamic',browser_run_trans entry returned,
    ⟨finalState,names.records⟩,heapBound,atomBound,encoded,growth,by rw [sourceEffects.events]; exact actualEffects,input'⟩


/-- COMPLETE actual Apply19 PRINT28 under SAME evaluator inputs. PrintMemory is
DERIVED from current common records/source spelling coherence; native caller,
full common state/root encoding/ordered I-O/exact ticks follow from actual PRINT.
Source name metadata and original16-bit heap window are explicit, not assumed runs. -/
theorem evaluation_apply_print_named (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st out : AssemblyLisp.EvalState) (metadata : SourceNames) (arguments first tail environment result : Ptr)
    (events : List X86.BiosEvent) (cost : Nat) (source : PrintBuiltinCost browserPrintContext metadata.spelling st arguments first environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail)) (ceiling : EvaluationCeiling)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env bounds st events (cost+1) ceiling fuel metadata.finish steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env bounds st metadata fuel steps pending hits s m dynamic)
    (window : st.data.next≤8192) :
    NamedEvaluationResult env bounds b out metadata result events (cost+1) ceiling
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
  obtain ⟨actions,s',w',run,post,memory,effects,frame⟩:=apply_print_correct env printer b bindings st out metadata.spelling m
    inputs.state.memory named.printMemory arguments first tail environment result events cost found originalSource
    fuel metadata.finish steps (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller w
    inputs.state.runtime inputs.instanceEq enough window inputs.noMutations outputRoom eventRoom
  have cacheEq : out.cache=st.cache := by rw [outEq]; rfl
  have state : EvaluationState env bounds out (fuel-(cost+1)) metadata.finish (steps+BitVec.ofNat 32 (cost+1))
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
  have sourceTrace:=print_source_trace (print_builtin_cost_erases browserPrintContext metadata.spelling originalSource)
  exact ⟨actions,s',m,w',pending,hits,dynamic,run,⟨state,named.records⟩,heap,inputs.atomBound,encoded,Nat.le_refl _,effects,
    effects.remainingInput inputs.input sourceTrace.keys.symm⟩


end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.NamedEvaluationState.printMemory
#print axioms SectorLisp.WasmBridge.RepairedReader.NamedEvaluationResult.erases
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_read_value_named
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_print_named

#print axioms SectorLisp.WasmBridge.RepairedReader.NamedEvaluationState.afterTick
#print axioms SectorLisp.WasmBridge.RepairedReader.NamedEvaluationState.afterPendingReset
