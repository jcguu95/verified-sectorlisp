import SectorLispWasm.InitialData
import SectorLispWasm.ReadMemory

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000

namespace SectorLisp.WasmBridge.InitialBuiltins
open Wasm SlispCompiler.Wasm

/-- The twelve names searched by the shipped runtime's physical pointer table. -/
def records : List (Nat × List X86.Byte) :=
  [(0, [78,73,76]), (4, [84]), (12, [81,85,79,84,69]),
   (18, [67,79,78,68]), (23, [82,69,65,68]), (28, [80,82,73,78,84]),
   (34, [67,65,82]), (38, [67,68,82]), (42, [67,79,78,83]),
   (47, [69,81]), (50, [65,84,79,77]), (471, [76,65,77,66,68,65])]

theorem count : records.length = 12 := by rfl

/-- The browser host accepts ASCII source and READ input. -/
def asciiName (name : List X86.Byte) : Bool := name.all (fun b => decide (b.toNat < 128))

theorem lookup_ascii_filter (token : List X86.Byte) (ascii : asciiName token = true)
    (records : List (Nat × List X86.Byte)) :
    X86.firstInitialName token (records.filter (fun e => asciiName e.2)) =
      X86.firstInitialName token records := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨offset,name⟩
    by_cases same : token = name
    · subst name
      simp [List.filter,ascii,X86.firstInitialName]
    · have other : name ≠ token := Ne.symm same
      cases keep : asciiName name <;> simp [List.filter,keep,X86.firstInitialName,other,ih]

/-- Original records plus the actual appended LAMBDA spelling. This pure lookup
compatibility is separate from the remaining every-node source metadata proof. -/
def originalRecords : List (Nat × List X86.Byte) :=
  X86.initialSymbolRecords ++ [(471,[76,65,77,66,68,65])]

theorem original_ascii_records : originalRecords.filter (fun e => asciiName e.2) = records := by
  decide_cbv

theorem initial_lookup_ascii (token : List X86.Byte) (ascii : asciiName token = true) :
    X86.firstInitialName token originalRecords = X86.firstInitialName token records := by
  rw [← lookup_ascii_filter token ascii originalRecords,original_ascii_records]


/-- The data payload preserves the original runtime bytes before its old frontier. -/
theorem original_prefix : InitialData.first.init.take 471 =
    (X86.Binary.bytes.take 471).map (BitVec.ofNat 8) := by
  decide_cbv

/-- The sole appended spelling occupies the old runtime frontier. -/
theorem lambda_suffix : InitialData.first.init.drop 471 = [76,65,77,66,68,65,0] := by
  decide_cbv

/-- All thirty-one original records retain their exact name bytes and terminating NUL.
Physical preservation does not assert equality of the two runtimes' name searches. -/
theorem original_layout : ∀ symbol : X86.InitialSymbol,
    let offset := X86.initialSymbolOffset symbol
    let name := X86.initialSymbolName symbol
    (∀ i : Fin name.length, InitialData.first.init[offset+i.val]? = some name[i.val]) ∧
    InitialData.first.init[offset+name.length]? = some 0 ∧ offset+name.length < 471 := by
  intro symbol
  cases symbol <;> decide_cbv

theorem original_names (symbol : X86.InitialSymbol) :
    NameStored InitialData.memory (X86.initialSymbolOffset symbol) (X86.initialSymbolName symbol) := by
  obtain ⟨bytes,nul,finish⟩ := original_layout symbol
  refine ⟨?_, ?_⟩
  · intro i byte found
    obtain ⟨bound,value⟩ := List.getElem?_eq_some_iff.mp found
    have physical := bytes ⟨i,bound⟩
    simp only [value] at physical
    rw [InitialData.byte_view]
    simp [show X86.initialSymbolOffset symbol+i < 478 by omega, physical]
  · rw [InitialData.byte_view]
    simp [show X86.initialSymbolOffset symbol+(X86.initialSymbolName symbol).length < 478 by omega, nul]

/-- Finite certificates for every byte, terminating NUL and four-byte table entry.
This only computes the exact decoded data payloads, never an allocated zero page. -/
theorem layout : ∀ j : Fin 12,
    let e := records[j.val]'(by rw [count]; exact j.isLt)
    (∀ i : Fin e.2.length,
      InitialData.first.init[e.1 + i.val]? = some e.2[i.val]) ∧
    InitialData.first.init[e.1 + e.2.length]? = some 0 ∧
    (∀ i : Fin e.2.length, e.2[i.val] ≠ 0) ∧
    e.1 + e.2.length < 478 ∧
    load32 (fun a => InitialData.table.init[a]?.getD 0) (4 * j.val) = BitVec.ofNat 32 e.1 := by
  decide_cbv

/-- Every name and NUL is stored in the ACTUAL initialized memory. -/
theorem names (j offset : Nat) (name : List X86.Byte)
    (found : records[j]? = some (offset, name)) :
    NameStored InitialData.memory offset name ∧ NoNul name ∧ offset + name.length < 478 := by
  obtain ⟨bound,entry⟩ := List.getElem?_eq_some_iff.mp found
  have spec := layout ⟨j, by rw [← count]; exact bound⟩
  simp only [entry] at spec
  obtain ⟨bytes,nul,nonzero,finish,_⟩ := spec
  refine ⟨⟨?_, ?_⟩, ?_, finish⟩
  · intro i byte hit
    obtain ⟨ib,ie⟩ := List.getElem?_eq_some_iff.mp hit
    have stored := bytes ⟨i,by simpa only [entry] using ib⟩
    simp only [ie] at stored
    rw [InitialData.byte_view]
    simp [show offset + i < 478 by omega, stored]
  · rw [InitialData.byte_view]
    simp [finish, nul]
  · intro i ib
    simpa only [entry] using nonzero ⟨i,by simpa only [entry] using ib⟩

/-- The exact little-endian table load returns each corresponding spelling offset. -/
theorem pointer (j offset : Nat) (name : List X86.Byte)
    (found : records[j]? = some (offset,name)) :
    load32 (memoryView InitialData.memory.data) (32768 + 4*j) = BitVec.ofNat 32 offset := by
  obtain ⟨bound,entry⟩ := List.getElem?_eq_some_iff.mp found
  have spec := layout ⟨j, by rw [← count]; exact bound⟩
  simp only [entry] at spec
  have limit : j < 12 := by rwa [count] at bound
  have byte (k : Nat) (hk : k < 4) :
      memoryView InitialData.memory.data (32768 + 4*j + k) =
        InitialData.table.init[4*j+k]?.getD 0 := by
    rw [InitialData.byte_view]
    simp [show ¬32768 + 4*j + k < 478 by omega,
      show 32768 ≤ 32768 + 4*j + k by omega,
      show 32768 + 4*j + k < 32816 by omega,
      show 32768 + 4*j + k - 32768 = 4*j+k by omega]
  have byte0 := byte 0 (by decide)
  simp only [Nat.add_zero] at byte0
  simpa only [load32, Nat.add_zero, byte0, byte 1 (by decide),
    byte 2 (by decide), byte 3 (by decide)] using spec.2.2.2.2

theorem stored : InternNamesStored InitialData.memory 0 records := by
  refine ⟨?_, ?_⟩
  · intro j offset name found
    simpa only [Nat.zero_add] using pointer j offset name found
  · intro j offset name found
    obtain ⟨nameStored,nonzero,finish⟩ := names j offset name found
    exact ⟨nameStored,nonzero,by omega⟩

/-- Initial READ memory has the actual builtin names, empty dynamic names and no cells. -/
theorem read_memory :
    ReadMemory (InitialRuntime.runtime records count).toReadRuntime
      (fun _ => none) 0 478 [] InitialData.memory := by
  refine ⟨stored, .nil 478, ?_, heapStored_empty _ _, ?_⟩
  · intro j offset name found
    exact (names j offset name found).2.2
  · rw [InitialData.memory_length]; exact Nat.le_refl _

/-- Machine state and physical READ representation refer to the SAME initialized
store and memory; neither builtin metadata nor a future execution is assumed. -/
theorem initial_reader :
    ReadRuntimeState (InitialRuntime.runtime records count).toReadRuntime
      0 1000000 478 0 0 0 0 InitializedStore.store InitialData.memory ∧
    ReadMemory (InitialRuntime.runtime records count).toReadRuntime
      (fun _ => none) 0 478 [] InitialData.memory := by
  obtain ⟨m,state⟩ := InitializedStore.reader_state records count
  have same : m = InitialData.memory :=
    Option.some.inj (state.memory.symm.trans InitialData.memory_lookup)
  subst m
  exact ⟨state,read_memory⟩

end SectorLisp.WasmBridge.InitialBuiltins

#print axioms SectorLisp.WasmBridge.InitialBuiltins.layout
#print axioms SectorLisp.WasmBridge.InitialBuiltins.original_prefix
#print axioms SectorLisp.WasmBridge.InitialBuiltins.lambda_suffix
#print axioms SectorLisp.WasmBridge.InitialBuiltins.original_layout
#print axioms SectorLisp.WasmBridge.InitialBuiltins.original_names
#print axioms SectorLisp.WasmBridge.InitialBuiltins.names
#print axioms SectorLisp.WasmBridge.InitialBuiltins.pointer
#print axioms SectorLisp.WasmBridge.InitialBuiltins.stored
#print axioms SectorLisp.WasmBridge.InitialBuiltins.read_memory
#print axioms SectorLisp.WasmBridge.InitialBuiltins.initial_reader

#print axioms SectorLisp.WasmBridge.InitialBuiltins.lookup_ascii_filter
#print axioms SectorLisp.WasmBridge.InitialBuiltins.original_ascii_records
#print axioms SectorLisp.WasmBridge.InitialBuiltins.initial_lookup_ascii
