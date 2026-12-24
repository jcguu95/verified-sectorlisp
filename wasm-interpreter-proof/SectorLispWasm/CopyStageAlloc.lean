import SectorLispWasm.CopyStaging

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual native allocation stores the logical copier's already-adjusted scratch fields. -/
theorem staging_alloc_call (s : StoreRecord) (caller : Frame) (inst : Instance) (m : Memory)
    (src heap : Heap) (mark base next address : Nat) (p q : Ptr)
    (h : AllocContext s inst m next) (after : base ≤ next)
    (stored : HeapStored (stagingHeap src heap mark base) next (memoryView m.data))
    (binding : caller.inst.funcs[12]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body)) :
    ReduceTrans
      (s,caller,[const32 (runtimeWord (mapPtr (C.renumber mark base) p)),
        const32 (runtimeWord (mapPtr (C.renumber mark base) q)),.basic (.call 12)])
      (fullAllocStore s m next h (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q),
        caller,[const32 (runtimeWord (.cell next))]) ∧
    HeapStored (stagingHeap src (write heap next (p,q)) mark base) (next+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next
        (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q)).data) := by
  obtain ⟨run,represented⟩ := alloc_call_execution s caller inst m (stagingHeap src heap mark base)
    next address (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q)
    h binding closure stored
  refine ⟨run,?_⟩
  rw [staging_heap_write src heap mark base next p q after]
  exact represented

/-- Entire actual copy allocation/return suffix refines a physical logical-heap write.
This discharges allocation and renumbering; recursive source/call-path duties remain separate. -/
theorem staging_copy_suffix (s : StoreRecord) (f : Frame) (m : Memory) (src heap : Heap)
    (mark base next address : Nat) (p q : Ptr) (h : AllocContext s f.inst m next)
    (stored : HeapStored (stagingHeap src heap mark base) next (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (limit : f.locs[1]? = some (.int32 (BitVec.ofNat 32 base)))
    (head : f.locs[5]? = some (.int32 (runtimeWord (mapPtr (C.renumber mark base) p))))
    (tail : f.locs[6]? = some (.int32 (runtimeWord (mapPtr (C.renumber mark base) q))))
    (locals : 7 < f.locs.length) (binding : f.inst.funcs[12]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body))
    (baseFits : base < 4294967296) (order : mark ≤ base) (after : base ≤ next) :
    ReduceTrans (s,f,copyAllocationSuffix)
      (fullAllocStore s m next h (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q),
        setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next)),
        [const32 (runtimeWord (mapPtr (C.renumber mark base) (.cell next)))]) ∧
    HeapStored (stagingHeap src (write heap next (p,q)) mark base) (next+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next
        (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q)).data) := by
  obtain ⟨run,represented⟩ := copy_allocation_suffix_execution s f m (stagingHeap src heap mark base)
    mark base next address (mapPtr (C.renumber mark base) p) (mapPtr (C.renumber mark base) q)
    h stored marker limit head tail locals binding closure baseFits after
  refine ⟨?_,?_⟩
  · simpa only [staging_root_adjustment mark base next order after] using run
  · rw [staging_heap_write src heap mark base next p q after]
    exact represented

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.staging_alloc_call
#print axioms SectorLisp.WasmBridge.staging_copy_suffix
