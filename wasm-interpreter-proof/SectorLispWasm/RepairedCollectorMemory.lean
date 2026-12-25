import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.CollectExactTicks
import SectorLispWasm.RepairedReadEvalMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The ACTUAL collector's low-byte frame and represented returned heap preserve
ordered builtin/dynamic names and atom capacity at the unchanged frontier. -/
theorem ReadMemory.afterCollector {env : ReadRuntime} {heap out : Heap} {count next finish : Nat}
    {dynamic : List (Nat × List X86.Byte)} {m m' : Memory}
    (memory : ReadMemory env heap count finish dynamic m) (frame : ScanPreserves m m' 65536)
    (growth : lengthMem m≤lengthMem m') (stored : HeapStored out next (memoryView m'.data))
    (covers : cellAddress next≤lengthMem m')
    (frontier : finish≤65536) : ReadMemory env out next finish dynamic m' := by
  have table : 32768+4*env.builtins.length≤65536 := by rw [env.builtinCount]; omega
  refine ⟨memory.builtinNames.afterScan frame (by simpa only [Nat.zero_add] using table) ?_,memory.dynamicNames.afterScan frame frontier,
    memory.builtinBefore,stored,Nat.le_trans memory.atomMemory growth,?_,?_⟩
  · intro j offset name found
    exact Nat.lt_of_lt_of_le (memory.builtinBefore j offset name found) frontier
  · intro index before; unfold cellAddress at covers ⊢; omega
  · intro address afterEnd below
    rw [frame address (by omega)]
    exact memory.atomTail address afterEnd below

/-- Actual CollectedState supplies domain/width/address/capacity from the returned
fresh heap and finite physical memory. Child pointer encoding is an explicit SOURCE
invariant still to be derived; no fetch or machine execution is assumed here. -/
theorem CollectedState.toAssocMemory {env : CopyRuntime} {heap : Heap} {next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory} (state : CollectedState env heap next fuel steps s m)
    (children : ∀ index p q, heap index=some (p,q) → Encodable p ∧ Encodable q) : AssocMemory heap next m := by
  refine ⟨state.stored,?_,?_,?_,?_,children⟩
  · intro index p q found
    by_cases h : index<next
    · exact h
    · have empty:=state.fresh index (by omega)
      rw [found] at empty
      contradiction
  · intro index below
    have cap:=env.addressBound; have limit:=state.nextBound
    unfold cellAddress at cap; omega
  · intro index below
    have cap:=env.addressBound; have limit:=state.nextBound
    unfold cellAddress at cap ⊢; omega
  · intro index below
    have covers:=state.covers
    unfold cellAddress at covers ⊢; omega

/-- Both atomic halfword loads survive GC's ACTUAL complete low-byte frame.
The returned allocated-cell representation is a separate source/heap duty. -/
theorem EvalMemory.afterCollector {st out : AssemblyLisp.EvalState} {m m' : Memory}
    (memory : EvalMemory st m) (heap : AssocMemory out.data.heap out.data.next m')
    (atomic : out.atomicFields=st.atomicFields) (frame : ScanPreserves m m' 65536)
    (growth : lengthMem m≤lengthMem m') : EvalMemory out m' := by
  refine ⟨heap,Nat.le_trans memory.atomMemory growth,?_⟩
  intro symbol p q found
  rw [atomic] at found
  obtain ⟨room,hp,hq,head,tail⟩:=memory.atoms symbol p q found
  refine ⟨room,hp,hq,?_,?_⟩
  · unfold halfAt
    rw [frame symbol (by omega),frame (symbol+1) (by omega)]
    exact head
  · unfold halfAt
    rw [frame (symbol+2) (by omega),frame (symbol+2+1) (by omega)]
    exact tail

/-- COMPLETE actual native16 returns ordered name representation at the original
frontier, alongside exact canonical source cost, counters, global/byte frames and
growth. No name post-state is assumed. Full EvalMemory/source-GC integration is open. -/
theorem collect_exact_reader_memory {env : CopyRuntime} {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    (represented : Represents src p v) (validSource : CopySourceValid src base) (valid : CopyPtrValid base p)
    (fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    (state : CopyRuntimeState env src src mark base base fuel steps s m)
    (budget : 3*v.cells+1≤fuel) (space : base+v.cells≤env.limit)
    (reader : ReadRuntime) (finish : Nat) (dynamic : List (Nat × List X86.Byte))
    (names : ReadMemory reader src base finish dynamic m) (frontier : finish≤65536)
    (b : HostBindings) (caller : Frame) (same : caller.inst=env.inst) (world : HostWorld)
    (address : Nat) (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some
      (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ out next root used s' m' w' actions,
      AssemblyLisp.CarFirstHeapCollect mark src base p out next root ∧ HeapCollectCost mark src base p out next root used ∧
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],world⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      CollectedState env out next (fuel-used) (steps+BitVec.ofNat 32 used) s' m' ∧
      ReadMemory reader out next finish dynamic m' ∧ used=1+3*(next-mark) ∧ next≤mark+v.cells ∧
      PairlisStoreFrame s s' ∧ lengthMem m≤lengthMem m' ∧ ScanPreserves m m' 65536 ∧ EvaluationEffects world w' [] := by
  obtain ⟨out,next,root,used,s',m',w',actions,source,costSpec,run,post,ticks,bound,globals,growth,bytes,effects⟩:=
    collect_exact_source_cost represented validSource valid fuel steps s m state budget space
      b caller same world address binding closure
  exact ⟨out,next,root,used,s',m',w',actions,source,costSpec,run,post,
    names.afterCollector bytes growth post.stored post.covers frontier,ticks,bound,globals,growth,bytes,effects⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadMemory.afterCollector
#print axioms SectorLisp.WasmBridge.RepairedReader.CollectedState.toAssocMemory
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.afterCollector
#print axioms SectorLisp.WasmBridge.RepairedReader.collect_exact_reader_memory
