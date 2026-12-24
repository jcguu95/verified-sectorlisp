import SectorLispWasm.PairlisNil
import SectorLispWasm.FieldRefinement

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Lookup shares exact evaluator/reader bindings with the already verified field runtime. -/
structure AssocRuntime extends BindingRuntime where
  field : FieldRuntime
  fieldInst : field.inst=inst
  fieldFuncs : field.funcs=funcs
  fieldCount : field.countAddress=1

/-- A common represented heap for successful finite lookups. Domain, physical capacity
and pointer encoding are source/data obligations, not assumed callee executions. -/
structure AssocMemory (heap : Heap) (count : Nat) (m : Memory) : Prop where
  stored : HeapStored heap count (memoryView m.data)
  domain : ∀ index p q, heap index=some (p,q) → index<count
  width : ∀ index, index<count → 32768+4*index<4294967296
  address : ∀ index, index<count → cellAddress index<4294967296
  capacity : ∀ index, index<count → cellAddress index+8≤lengthMem m
  children : ∀ index p q, heap index=some (p,q) → Encodable p ∧ Encodable q

/-- Every successful original fetch is a cell in the common allocated heap. -/
theorem AssocMemory.fetch_cell {heap : Heap} {count : Nat} {m : Memory}
    (memory : AssocMemory heap count m) {ptr p q : Ptr}
    (fetch : Lisp.fetch heap ptr=some (p,q)) :
    ∃ index, ptr=.cell index ∧ heap index=some (p,q) ∧ index<count ∧
      Encodable ptr ∧ Encodable p ∧ Encodable q := by
  cases ptr with
  | atom symbol => cases fetch
  | cell index =>
    have found : heap index=some (p,q) := fetch
    have allocated:=memory.domain index p q found
    exact ⟨index,rfl,found,allocated,memory.width index allocated,memory.children index p q found⟩

/-- The represented source fetch supplies both complete actual car10/cdr11 invocations. -/
theorem AssocMemory.fields {env : AssocRuntime} {heap : Heap} {count fuel finish : Nat}
    {steps cache pending scratch : I32} {s : StoreRecord} {m : Memory}
    (memory : AssocMemory heap count m)
    (state : ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m)
    (f : Frame) (instanceEq : f.inst=env.inst) {ptr p q : Ptr}
    (fetch : Lisp.fetch heap ptr=some (p,q)) :
    ReduceTrans (s,f,[const32 (runtimeWord ptr),.basic (.call 10)]) (s,f,[const32 (runtimeWord p)]) ∧
    ReduceTrans (s,f,[const32 (runtimeWord ptr),.basic (.call 11)]) (s,f,[const32 (runtimeWord q)]) := by
  obtain ⟨index,equal,found,allocated,encoded,hp,hq⟩:=memory.fetch_cell fetch
  subst ptr
  exact field_cell_refines env.field s f m heap index count p q
    {env.countTemplate with val:=.int32 (BitVec.ofNat 32 count)}
    (instanceEq.trans env.fieldInst.symm) (state.funcs.trans env.fieldFuncs.symm)
    (by rw [env.fieldCount]; exact state.countLookup) rfl (memory.width index allocated) state.countFits allocated
    state.memory (memory.address index allocated) (memory.capacity index allocated) memory.stored found

/-- Encoded source cells cannot trigger the native empty-environment guard. -/
theorem assoc_cell_nonzero (index : Nat) (encoded : Encodable (.cell index)) :
    runtimeWord (.cell index)≠0 := by
  intro zero
  have tag:=copy_cell_tag index encoded
  rw [zero] at tag
  simp at tag

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.AssocMemory.fetch_cell
#print axioms SectorLisp.WasmBridge.AssocMemory.fields
#print axioms SectorLisp.WasmBridge.assoc_cell_nonzero
