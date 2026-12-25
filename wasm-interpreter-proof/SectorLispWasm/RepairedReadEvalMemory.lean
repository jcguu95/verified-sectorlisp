import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadHeapMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Existing partial atomic-field reads lie wholly below the old atom frontier.
This is an INITIAL source-domain invariant, to be supplied by initialization;
newly interned names do not extend that partial domain by fiat. -/
def ReaderAtomicBelow (st : AssemblyReader.ReaderState) : Prop :=
  ∀ symbol p q, st.eval.atomicFields symbol=some (p,q) → symbol+3<st.finish

/-- Source atomic-map equality and frontier growth retain the protected domain after READ. -/
theorem ReaderAtomicBelow.afterRead {st out : AssemblyReader.ReaderState}
    (below : ReaderAtomicBelow st) (atomic : out.eval.atomicFields=st.eval.atomicFields)
    (frontier : st.finish≤out.finish) : ReaderAtomicBelow out := by
  intro symbol p q found
  rw [atomic] at found
  exact Nat.lt_of_lt_of_le (below symbol p q found) frontier

/-- The ACTUAL lower-byte frame and source partial-map equality restore both atomic
halfword loads. Together with the proved allocated-cell representation this is full EvalMemory. -/
theorem EvalMemory.afterRead {st out : AssemblyReader.ReaderState} {m m' : Memory}
    (memory : EvalMemory st.eval m) (below : ReaderAtomicBelow st)
    (heap : AssocMemory out.eval.data.heap out.eval.data.next m')
    (atomic : out.eval.atomicFields=st.eval.atomicFields)
    (frame : ScanPreserves m m' st.finish) (growth : lengthMem m≤lengthMem m') :
    EvalMemory out.eval m' := by
  refine ⟨heap,Nat.le_trans memory.atomMemory growth,?_⟩
  intro symbol p q found
  rw [atomic] at found
  obtain ⟨room,hp,hq,head,tail⟩:=memory.atoms symbol p q found
  have domainBound:=below symbol p q found
  refine ⟨room,hp,hq,?_,?_⟩
  · unfold halfAt
    rw [frame symbol (by omega),frame (symbol+1) (by omega)]
    exact head
  · unfold halfAt
    rw [frame (symbol+2) (by omega),frame (symbol+2+1) (by omega)]
    exact tail

/-- Complete actual native31, every scanner/object/list child and normal caller return,
with FULL evaluator state and EvalMemory. The existing atomic domain must lie below
its initial frontier; this is explicit initialization work, not a post-state/run oracle. -/
theorem evaluator_read_memory_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st.eval m) (below : ReaderAtomicBelow st)
    (inputs : ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic) :
    ∃ actions s' m' w' dynamic' consumed,
      BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
        ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      EvaluatorState env out.eval.data.next (fuel-cost) out.finish (steps+BitVec.ofNat 32 cost)
        (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
      EvalMemory out.eval m' ∧ Encodable value ∧ ReaderAtomicBelow out ∧
      out.eval.atomicFields=st.eval.atomicFields ∧
      ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
      ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
      ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧ ScanInput w' out.eval.world.keys ∧
      ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  obtain ⟨actions,s',m',w',dynamic',consumed,run,result,heap,encoded,atomic,names,pages,growth,
      sourceEffects,effects,input',globalsFrame,bytesFrame⟩:=
    evaluator_read_heap_correct env bounds b source s caller m w fuel steps hits dynamic state memory inputs
  exact ⟨actions,s',m',w',dynamic',consumed,run,result,memory.afterRead below heap atomic bytesFrame growth,
    encoded,below.afterRead atomic sourceEffects.frontier,atomic,names,pages,growth,
    sourceEffects,effects,input',globalsFrame,bytesFrame⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderAtomicBelow.afterRead
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.afterRead
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_read_memory_correct
