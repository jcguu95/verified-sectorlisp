import SectorLispWasm.EvalMemory
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalSymbol
import SectorLispWasm.FieldAtom

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- A common representation for the evaluator's full fetch relation. Allocated cells use
32-bit fields; original atomic fields use the actual unsigned 16-bit loads below32768.
These are memory/source facts, not assumed field-call executions. -/
abbrev EvalMemory := SectorLisp.WasmBridge.EvalMemory

/-- Every encoded pointer satisfies the native decoder's atom-or-aligned-cell check. -/
theorem encoded_pointer_valid {p : Ptr} (encoded : Encodable p) :
    (runtimeWord p).toNat<32768 ∨ runtimeWord p &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0 := by
  cases p with
  | atom symbol =>
    left; rw [runtimeWord_toNat encoded]; exact encoded
  | cell index => exact Or.inr (source_cell_aligned index encoded)

/-- The full original fetch supplies the argument and field encodings needed by guards/calls. -/
theorem EvalMemory.fetch_encoded {st : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory st m) {ptr p q : Ptr} (found : AssemblyLisp.fetch st ptr=some (p,q)) :
    Encodable ptr ∧ Encodable p ∧ Encodable q := by
  cases ptr with
  | atom symbol =>
    obtain ⟨room,hp,hq,_,_⟩:=memory.atoms symbol p q found
    exact ⟨by change symbol<32768; omega,hp,hq⟩
  | cell index =>
    obtain ⟨_,_,_,_,encoded,hp,hq⟩:=memory.toAssocMemory.fetch_cell (ptr:=.cell index) found
    exact ⟨encoded,hp,hq⟩

/-- Both complete native car10/cdr11 calls follow from the original evaluator fetch,
including NIL/symbol atomic fields and allocated cell fields. -/
theorem EvalMemory.fields {env : AssocRuntime} {st : AssemblyLisp.EvalState} {fuel finish : Nat}
    {steps cache pending scratch : I32} {s : StoreRecord} {m : Memory}
    (memory : EvalMemory st m)
    (state : ReadRuntimeState env.toReadRuntime st.data.next fuel finish steps cache pending scratch s m)
    (f : Frame) (instanceEq : f.inst=env.inst) {ptr p q : Ptr}
    (found : AssemblyLisp.fetch st ptr=some (p,q)) :
    ReduceTrans (s,f,[const32 (runtimeWord ptr),.basic (.call 10)]) (s,f,[const32 (runtimeWord p)]) ∧
    ReduceTrans (s,f,[const32 (runtimeWord ptr),.basic (.call 11)]) (s,f,[const32 (runtimeWord q)]) := by
  cases ptr with
  | cell index => exact AssocMemory.fields memory.toAssocMemory state f instanceEq found
  | atom symbol =>
    obtain ⟨room,hp,hq,head,tail⟩:=memory.atoms symbol p q found
    have atomEncoded : Encodable (.atom symbol) := by change symbol<32768; omega
    have address : (runtimeWord (.atom symbol)).toNat=symbol :=runtimeWord_toNat atomEncoded
    have validHead : (halfAt m symbol).toNat<32768 ∨ halfAt m symbol &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0 := by
      rw [head]; exact encoded_pointer_valid hp
    have validTail : (halfAt m (symbol+2)).toNat<32768 ∨ halfAt m (symbol+2) &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0 := by
      rw [tail]; exact encoded_pointer_valid hq
    have capacity:=memory.atomMemory
    have car:=car_atom_correct env.field s f m (runtimeWord (.atom symbol))
      (instanceEq.trans env.fieldInst.symm) (state.funcs.trans env.fieldFuncs.symm)
      (by rw [address]; exact room) state.memory (by rw [address]; omega)
      (by rw [address]; exact validHead) (by rw [address]; exact validTail)
    have cdr:=cdr_atom_correct env.field s f m (runtimeWord (.atom symbol))
      (instanceEq.trans env.fieldInst.symm) (state.funcs.trans env.fieldFuncs.symm)
      (by rw [address]; exact room) state.memory (by rw [address]; omega)
      (by rw [address]; exact validHead) (by rw [address]; exact validTail)
    constructor
    · simpa only [address,Nat.add_zero,head] using car
    · simpa only [address,tail] using cdr

/-- The actual ensure/store-cell update preserves every original atomic field. -/
theorem EvalMemory.afterAlloc {st : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory st m) (p q : Ptr) (hp : Encodable p) (hq : Encodable q)
    (width : 32768+4*st.data.next<4294967296) (address : cellAddress st.data.next<4294967296)
    (capacity : cellAddress st.data.next+8≤lengthMem (ensuredMemory m (allocEnd st.data.next))) :
    EvalMemory (AssemblyLisp.alloc st p q)
      (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) := by
  have heap:=memory.toAssocMemory.afterAlloc p q hp hq width address capacity
  have frame:=read_allocation_atom_frame m st.data.next p q capacity
  have growth : lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) := by
    rw [cellMemory_length _ _ _ _ capacity]; exact ensuredMemory_length_mono _ _
  refine ⟨heap,Nat.le_trans memory.atomMemory growth,?_⟩
  intro symbol a c found
  obtain ⟨room,ha,hc,head,tail⟩:=memory.atoms symbol a c found
  refine ⟨room,ha,hc,?_,?_⟩
  · unfold halfAt
    rw [frame symbol (by omega),frame (symbol+1) (by omega)]
    exact head
  · unfold halfAt
    rw [frame (symbol+2) (by omega),frame (symbol+2+1) (by omega)]
    exact tail

/-- Existing cell capacities, or the initial atom page for an empty heap,
cover the current heap frontier without any scratch-capacity assumption. -/
theorem EvalMemory.heap_frontier {st : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory st m) : cellAddress st.data.next≤lengthMem m := by
  by_cases zero : st.data.next=0
  · simpa only [zero,cellAddress,Nat.mul_zero,Nat.add_zero] using memory.atomMemory
  · have before : st.data.next-1<st.data.next := by omega
    have room:=memory.capacity (st.data.next-1) before
    unfold cellAddress at room ⊢; omega

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.encoded_pointer_valid
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.fetch_encoded
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.fields
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.afterAlloc
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.heap_frontier
