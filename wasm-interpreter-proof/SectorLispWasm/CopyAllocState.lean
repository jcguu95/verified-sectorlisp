import SectorLispWasm.CopyMemoryState

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Complete actual allocation retains the recursive source/scratch/resource invariant. -/
theorem CopyRuntimeState.afterAlloc {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (positive : 0 < fuel) (room : next < env.limit) (p q : Ptr) :
    let ctx := state.allocContext positive room
    let head := mapPtr (C.renumber mark base) p
    let tail := mapPtr (C.renumber mark base) q
    CopyRuntimeState env src (write heap next (p,q)) mark base (next+1) (fuel-1) (steps+1)
      (fullAllocStore s m next ctx head tail)
      (cellMemory (ensuredMemory m (allocEnd next)) next head tail) := by
  let ctx := state.allocContext positive room
  let head := mapPtr (C.renumber mark base) p
  let tail := mapPtr (C.renumber mark base) q
  have subtract : BitVec.ofNat 32 fuel - 1 = BitVec.ofNat 32 (fuel-1) := by
    simpa using (BitVec.ofNat_sub_ofNat_of_le fuel 1 (by decide) (by omega))
  obtain ⟨countResult,fuelResult,stepsResult,funcsResult,_,memoryResult⟩ :=
    fullAllocStore_observations s env.inst m next ctx head tail
  obtain ⟨address,pages,maximum,covers⟩ := state.allocationMemory room head tail
  have stored := heapStored_cellMemory (heapStored_ensuredMemory state.stored (allocEnd next)) head tail
    (by
      obtain ⟨old,whole,_⟩ := state.pages
      have bound := ctx.endBound
      have finish := allocEnd_toNat next (by omega)
      simpa only [finish] using ensuredMemory_covers m (allocEnd next) old whole)
  change HeapStored (write (stagingHeap src heap mark base) next
    (mapPtr (C.renumber mark base) p,mapPtr (C.renumber mark base) q)) (next+1)
    (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next head tail).data) at stored
  rw [← staging_heap_write src heap mark base next p q state.lower] at stored
  refine {
    funcs := funcsResult.trans state.funcs
    countLookup := ?_
    fuelLookup := ?_
    stepsLookup := ?_
    limitLookup := ?_
    fuelFits := by have bound := state.fuelFits; omega
    nextBound := by omega
    memory := memoryResult
    address := address
    pages := pages
    maximum := maximum
    covers := covers
    stored := stored
    fresh := freshFrom_write state.fresh (p,q)
    order := state.order
    lower := by have bound := state.lower; omega }
  · simpa only [ctx,CopyRuntimeState.allocContext] using countResult
  · simpa only [ctx,CopyRuntimeState.allocContext,subtract] using fuelResult
  · simpa only [ctx,CopyRuntimeState.allocContext] using stepsResult
  · change (writeGlobal _ 1 _ _).globals[5]? = _
    rw [global_write_other _ 1 5 _ _ (by decide)]
    change (ensureStore (copyTickStore env s fuel steps) m (allocEnd next)).globals[5]? = _
    rw [(ensureStore_fields (copyTickStore env s fuel steps) m (allocEnd next)).2.2]
    exact (state.afterTick positive).limitLookup

/-- Native alloc execution and its invariant consequence use only concrete state/resource premises. -/
theorem CopyRuntimeState.allocExecution {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (positive : 0 < fuel) (room : next < env.limit) (p q : Ptr)
    (caller : Frame) (sameInstance : caller.inst = env.inst) :
    let ctx := state.allocContext positive room
    let head := mapPtr (C.renumber mark base) p
    let tail := mapPtr (C.renumber mark base) q
    ReduceTrans
      (s,caller,[const32 (runtimeWord head),const32 (runtimeWord tail),.basic (.call 12)])
      (fullAllocStore s m next ctx head tail,caller,[const32 (runtimeWord (.cell next))]) ∧
    CopyRuntimeState env src (write heap next (p,q)) mark base (next+1) (fuel-1) (steps+1)
      (fullAllocStore s m next ctx head tail)
      (cellMemory (ensuredMemory m (allocEnd next)) next head tail) := by
  let ctx := state.allocContext positive room
  refine ⟨?_,state.afterAlloc positive room p q⟩
  have run := alloc_call_execution s caller env.inst m (stagingHeap src heap mark base)
    next env.allocAddress (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q)
    ctx (by rw [sameInstance]; exact env.allocBinding)
    (by rw [state.funcs]; exact env.allocClosure) state.stored
  exact run.1

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.afterAlloc
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.allocExecution
