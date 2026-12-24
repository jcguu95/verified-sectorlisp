import SectorLispWasm.Ensure

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def ensuredMemory (m : Memory) (finish : I32) : Memory :=
  if memSize m < ceilingPages finish.toNat then grownMemory m (ceilingPages finish.toNat-memSize m) else m

/-- The actual resulting store contains the exact grown or unchanged memory. -/
theorem ensureStore_lookup (s : StoreRecord) (m : Memory) (finish : I32)
    (found : s.mems[0]? = some m) :
    (ensureStore s m finish).mems[0]? = some (ensuredMemory m finish) := by
  unfold ensureStore ensuredMemory
  split
  · simp [updSMem,updateListAt]
  · exact found

/-- Both ensure paths preserve all pre-existing bytes. -/
theorem ensuredMemory_view (m : Memory) (finish : I32) :
    memoryView (ensuredMemory m finish).data = memoryView m.data := by
  unfold ensuredMemory
  split
  · exact grownMemory_view _ _
  · rfl

/-- The complete memory result has enough space for the requested end address. -/
theorem ensuredMemory_covers (m : Memory) (finish : I32) (old : Nat)
    (wholePages : lengthMem m = old*pageSize) :
    finish.toNat ≤ lengthMem (ensuredMemory m finish) := by
  have size : memSize m = old := by simp [memSize,wholePages,pageSize]
  have cover := ceilingPages_covers finish.toNat
  unfold ensuredMemory
  split
  · rename_i grow
    rw [size] at grow
    have sum : old+(ceilingPages finish.toNat-old) = ceilingPages finish.toNat := by omega
    rw [grownMemory_length,size,wholePages,← Nat.add_mul,sum]
    exact cover
  · rename_i grow
    rw [size] at grow
    rw [wholePages]
    exact Nat.le_trans cover (Nat.mul_le_mul_right pageSize (Nat.le_of_not_gt grow))

/-- Preserving the byte view preserves the original source heap representation. -/
theorem heapStored_ensuredMemory {heap : Heap} {next : Nat} {m : Memory}
    (stored : HeapStored heap next (memoryView m.data)) (finish : I32) :
    HeapStored heap next (memoryView (ensuredMemory m finish).data) := by
  rw [ensuredMemory_view]; exact stored

theorem ensureStore_fields (s : StoreRecord) (m : Memory) (finish : I32) :
    (ensureStore s m finish).funcs = s.funcs ∧
    (ensureStore s m finish).tables = s.tables ∧
    (ensureStore s m finish).globals = s.globals := by
  unfold ensureStore
  split <;> exact ⟨rfl,rfl,rfl⟩

/-- Full native ensure call including its exact initial locals and caller return. -/
theorem ensure_call_execution (s : StoreRecord) (caller : Frame) (inst : Instance)
    (m : Memory) (finish : I32) (old ensureAddress requireAddress : Nat)
    (ensureBinding : caller.inst.funcs[7]? = some ensureAddress)
    (ensureClosure : s.funcs[ensureAddress]? = some
      (.funcNative inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body))
    (memoryBinding : inst.memory[0]? = some 0) (memoryLookup : s.mems[0]? = some m)
    (wholePages : lengthMem m = old*pageSize) (address : m.type.address = .i32) (oldFits : old < 65536)
    (nowrap : finish.toNat+65535 < 4294967296)
    (capacity : max old (ceilingPages finish.toNat) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (max old (ceilingPages finish.toNat) ≤ ·) = true)
    (requireBinding : inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,caller,[const32 finish,.basic (.call 7)])
      (ensureStore s m finish,caller,[]) := by
  let frame : Frame := {locs := [.int32 finish,.int32 0,.int32 0],inst := inst}
  have exec := ensure_body_execution s frame m finish old requireAddress (by simp [frame]) (by simp [frame])
    memoryBinding memoryLookup wholePages address oldFits nowrap capacity maximum requireBinding requireClosure
  simpa [frame,nZeros,bitzero,vToEList,const32] using
    call_native_execution s (ensureStore s m finish) caller (ensureFrame frame m finish) inst 7 ensureAddress
      [.i32] [] [.i32,.i32] EnsureBody.body [.int32 finish] [] ensureBinding ensureClosure rfl rfl exec

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensureStore_lookup
#print axioms SectorLisp.WasmBridge.ensuredMemory_view
#print axioms SectorLisp.WasmBridge.ensuredMemory_covers
#print axioms SectorLisp.WasmBridge.heapStored_ensuredMemory
#print axioms SectorLisp.WasmBridge.ensureStore_fields
#print axioms SectorLisp.WasmBridge.ensure_call_execution
