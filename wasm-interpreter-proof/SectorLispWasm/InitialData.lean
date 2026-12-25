import SectorLispWasm.InitializedStore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.InitialData
open Wasm ModuleInitialization

/-- The exact three data declarations of the decoded shipped module. -/
def first : ModuleData := ModuleFields.data[0]'(by decide)
def table : ModuleData := ModuleFields.data[1]'(by decide)
def empty : ModuleData := ModuleFields.data[2]'(by decide)

theorem declarations : module.data = [first, table, empty] := by rfl
theorem sizes : (first.init.length, table.init.length, empty.init) = (478, 48, []) := by rfl

/-- The actual sparse one-page memory followed by the two nonempty data writes. -/
def fresh : Memory := memMk ⟨.i32, ⟨1, some 2048⟩⟩
def withNames : Memory := {fresh with data := fresh.data.splice 0 first.init}
def memory : Memory := {withNames with data := withNames.data.splice 32768 table.init}

theorem fresh_length : lengthMem fresh = 65536 := by
  simp [fresh, memMk, lengthMem, pageSize]

theorem names_length : lengthMem withNames = 65536 := by
  change max (lengthMem fresh) (min 0 (lengthMem fresh) + first.init.length) = _
  rw [fresh_length]
  rfl

theorem memory_length : lengthMem memory = 65536 := by
  change max (lengthMem withNames) (min 32768 (lengthMem withNames) + table.init.length) = _
  rw [names_length]
  rfl

theorem splice_empty (m : MemoryList) (off : Nat) : m.splice off [] = m := by
  apply MemoryList.ext_data
  rw [MemoryList.data_splice]
  simp only [List.append_nil, List.length_nil, Nat.add_zero, List.take_append_drop]

private theorem empty_splice : memory.data.splice 65536 empty.init = memory.data := by
  change memory.data.splice 65536 [] = memory.data
  exact splice_empty _ _

/-- Construct the exact stores written by each successful actual data initializer. -/
theorem first_write : initMem allocated inst 0 first = .ok {allocated with mems := [withNames]} := by
  apply initMem_ok_iff.mpr
  refine ⟨0, fresh, ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [AllocatedProfile.allocated_memory]; rfl
  · rw [fresh_length]; change 0 + 478 ≤ 65536; decide
  · rw [AllocatedProfile.allocated_memory]; rfl

theorem table_write : initMem {allocated with mems := [withNames]} inst 32768 table =
    .ok {allocated with mems := [memory]} := by
  apply initMem_ok_iff.mpr
  refine ⟨0, withNames, ?_, rfl, ?_, rfl⟩
  · rfl
  · rw [names_length]; change 32768 + 48 ≤ 65536; decide

theorem empty_write : initMem {allocated with mems := [memory]} inst 65536 empty =
    .ok {allocated with mems := [memory]} := by
  apply initMem_ok_iff.mpr
  refine ⟨0, memory, ?_, rfl, ?_, ?_⟩
  · rfl
  · rw [memory_length]; change 65536 + 0 ≤ 65536; decide
  · simp only [empty_splice, List.set_cons_zero]

/-- Identify the SAME deterministic initialized store with its actual sparse memory. -/
theorem store_memory : InitializedStore.store = {allocated with mems := [memory]} := by
  have writes : initMems allocated inst (dataOffsets.map AddressOperand.unsigned) module.data =
      .ok {allocated with mems := [memory]} := by
    rw [declarations]
    change initMems allocated inst [0, 32768, 65536] [first, table, empty] = _
    simp only [initMems.eq_def, first_write, table_write, empty_write]
  exact Except.ok.inj (InitializedStore.initializes.symm.trans writes)

theorem memory_lookup : InitializedStore.store.mems[0]? = some memory := by
  rw [store_memory]; rfl

/-- Pointwise bounded splice; no whole zero-page list is evaluated. -/
theorem splice_view (m : MemoryList) (off : Nat) (bytes : List Byte)
    (bound : off + bytes.length ≤ m.lengthMem) (a : Nat) :
    memoryView (m.splice off bytes) a =
      if a < off then memoryView m a
      else if a < off + bytes.length then bytes[a - off]?.getD 0
      else memoryView m a := by
  have offBound : off ≤ m.lengthMem := by omega
  simp only [memoryView, ← MemoryList.data_getElem?, MemoryList.data_splice,
    List.getElem?_append, List.getElem?_take, List.getElem?_drop,
    List.length_append, List.length_take, MemoryList.length_data,
    Nat.min_eq_left offBound]
  by_cases before : a < off
  · simp [before, show a < off + bytes.length by omega]
  · by_cases inside : a < off + bytes.length
    · simp [before, inside]
    · simp [before, inside, show off + bytes.length + (a - (off + bytes.length)) = a by omega]

theorem fresh_view (a : Nat) : memoryView fresh.data a = 0 := by
  by_cases bound : a < 65536
  · have h := MemoryList.memory_list_ax_lookup_make a 65536 (0 : Byte) bound
    simpa [fresh, memMk, pageSize, memoryView] using congrArg (fun b => b.getD 0) h
  · have h := MemoryList.memory_list_ax_lookup_out_of_bounds fresh.data a
      (by change lengthMem fresh ≤ a; rw [fresh_length]; omega)
    simp only [memoryView, h, Option.getD_none]

/-- Exact initialized bytes across both nonempty segments and the untouched region. -/
theorem byte_view (a : Nat) : memoryView memory.data a =
    if a < 478 then first.init[a]?.getD 0
    else if 32768 ≤ a ∧ a < 32816 then table.init[a - 32768]?.getD 0
    else 0 := by
  have namesBound : 0 + first.init.length ≤ fresh.data.lengthMem := by
    change 0 + 478 ≤ lengthMem fresh; rw [fresh_length]; decide
  have tableBound : 32768 + table.init.length ≤ withNames.data.lengthMem := by
    change 32768 + 48 ≤ lengthMem withNames; rw [names_length]; decide
  change memoryView (withNames.data.splice 32768 table.init) a = _
  rw [splice_view _ _ _ tableBound]
  change (if a < 32768 then memoryView (fresh.data.splice 0 first.init) a
    else if a < 32768 + table.init.length then table.init[a - 32768]?.getD 0
    else memoryView (fresh.data.splice 0 first.init) a) = _
  simp only [splice_view _ _ _ namesBound, fresh_view]
  change (if a < 32768 then (if a < 0 then 0 else if a < 0 + 478 then first.init[a - 0]?.getD 0 else 0)
    else if a < 32768 + 48 then table.init[a - 32768]?.getD 0
    else (if a < 0 then 0 else if a < 0 + 478 then first.init[a - 0]?.getD 0 else 0)) = _
  by_cases low : a < 478
  · simp [low, show a < 32768 by omega]
  · by_cases tableLow : a < 32768
    · simp [low, tableLow, show ¬32768 ≤ a by omega]
    · simp [low, tableLow, show 32768 ≤ a by omega]

end SectorLisp.WasmBridge.InitialData

#print axioms SectorLisp.WasmBridge.InitialData.declarations
#print axioms SectorLisp.WasmBridge.InitialData.splice_empty
#print axioms SectorLisp.WasmBridge.InitialData.first_write
#print axioms SectorLisp.WasmBridge.InitialData.table_write
#print axioms SectorLisp.WasmBridge.InitialData.empty_write
#print axioms SectorLisp.WasmBridge.InitialData.store_memory
#print axioms SectorLisp.WasmBridge.InitialData.memory_lookup
#print axioms SectorLisp.WasmBridge.InitialData.splice_view
#print axioms SectorLisp.WasmBridge.InitialData.byte_view
