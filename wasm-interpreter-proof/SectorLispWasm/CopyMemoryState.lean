import SectorLispWasm.CopyTickState

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Ensure preserves the address type and optional maximum while changing the minimum. -/
theorem ensuredMemory_type_fields (m : Memory) (finish : I32) :
    (ensuredMemory m finish).type.address = m.type.address ∧
    (ensuredMemory m finish).type.limits.max = m.type.limits.max := by
  unfold ensuredMemory
  split <;> exact ⟨rfl,rfl⟩

/-- The real ensured memory has a whole-page size bounded by the larger requested/old size. -/
theorem ensuredMemory_pages (m : Memory) (finish : I32) (old bound : Nat)
    (whole : lengthMem m = old*pageSize) (oldBound : old ≤ bound)
    (targetBound : ceilingPages finish.toNat ≤ bound) :
    ∃ pages, lengthMem (ensuredMemory m finish) = pages*pageSize ∧ pages ≤ bound := by
  have size : memSize m = old := by simp [memSize,whole,pageSize]
  unfold ensuredMemory
  split
  · rename_i grow
    rw [size] at grow
    refine ⟨ceilingPages finish.toNat,?_,targetBound⟩
    rw [grownMemory_length,whole,size,← Nat.add_mul]
    congr 1
    omega
  · exact ⟨old,whole,oldBound⟩

/-- Concrete allocation memory is large enough for its new frontier and keeps the capacity contract. -/
theorem CopyRuntimeState.allocationMemory {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (room : next < env.limit) (p q : Ptr) :
    let result := cellMemory (ensuredMemory m (allocEnd next)) next p q
    result.type.address = .i32 ∧
    (∃ pages, lengthMem result = pages*pageSize ∧ pages ≤ env.maxPages) ∧
    result.type.limits.max.all (env.maxPages ≤ ·) = true ∧
    cellAddress (next+1) ≤ lengthMem result := by
  obtain ⟨old,whole,oldBound⟩ := state.pages
  have bound : cellAddress next+8 < 4294967296 := by
    have cap := env.addressBound
    unfold cellAddress at cap ⊢
    omega
  have finish : (allocEnd next).toNat = cellAddress next+8 := allocEnd_toNat next bound
  have target : ceilingPages (allocEnd next).toNat ≤ env.maxPages := by
    rw [finish]
    have cap := env.pageBound
    unfold ceilingPages cellAddress at cap ⊢
    omega
  have covers : cellAddress next+8 ≤ lengthMem (ensuredMemory m (allocEnd next)) := by
    simpa only [finish] using ensuredMemory_covers m (allocEnd next) old whole
  have length := cellMemory_length (ensuredMemory m (allocEnd next)) next p q covers
  obtain ⟨pages,pagesLength,pagesBound⟩ := ensuredMemory_pages m (allocEnd next) old env.maxPages whole oldBound target
  have fields := ensuredMemory_type_fields m (allocEnd next)
  refine ⟨?_,⟨pages,length.trans pagesLength,pagesBound⟩,?_,?_⟩
  · change (ensuredMemory m (allocEnd next)).type.address = .i32
    exact fields.1.trans state.address
  · change (ensuredMemory m (allocEnd next)).type.limits.max.all (env.maxPages ≤ ·) = true
    rw [fields.2]
    exact state.maximum
  · rw [length]
    have address : cellAddress (next+1) = cellAddress next+8 := by simp [cellAddress]; omega
    rw [address]
    exact covers

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensuredMemory_type_fields
#print axioms SectorLisp.WasmBridge.ensuredMemory_pages
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.allocationMemory
