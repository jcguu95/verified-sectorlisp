import SectorLispWasm.ScanPreserves
import SectorLispWasm.InternRepresentation

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- The actual memory.grow path never removes pre-existing bytes. -/
theorem ensuredMemory_length_mono (m : Memory) (finish : I32) :
    lengthMem m ≤ lengthMem (ensuredMemory m finish) := by
  unfold ensuredMemory
  split
  · rw [grownMemory_length]; omega
  · exact Nat.le_refl _

/-- A scanner append can grow memory but cannot reduce its initial capacity. -/
theorem scan_prepared_length_mono (bounds : ScanBounds) (m : Memory) (token : List X86.Byte)
    (pending : X86.Byte) (memory : ScanMemory bounds m) (fits : token.length≤bounds.maxToken) :
    lengthMem m ≤ lengthMem (scanPreparedMemory m bounds.scratch token pending) := by
  unfold scanPreparedMemory
  split
  · exact Nat.le_refl _
  · obtain ⟨old,whole,_⟩:=memory.pages
    have finish:=bounds.end_nat token.length fits
    have room : (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 token.length).toNat+1≤
        lengthMem (ensuredMemory m (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 token.length+1)) := by
      have sum : (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 token.length).toNat+1=
          bounds.scratch+token.length+1 := by
        have a : (BitVec.ofNat 32 bounds.scratch).toNat=bounds.scratch := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
        have n : (BitVec.ofNat 32 token.length).toNat=token.length := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
        have h:=scan_append_address_bounds (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 token.length)
          (by rw [a,n]; have h:=bounds.addressBound; omega)
        rw [h.1,a,n]
      rw [sum,←finish]; exact ensuredMemory_covers m _ old whole
    unfold scratchAppendMemory
    rw [byteMemory_length _ _ _ room]
    exact ensuredMemory_length_mono _ _

/-- All four bytes of a word fully below scratch retain their original value. -/
theorem ScanPreserves.load32 {m m' : Memory} {scratch : Nat} (frame : ScanPreserves m m' scratch)
    (address : Nat) (below : address+4≤scratch) :
    load32 (memoryView m'.data) address=load32 (memoryView m.data) address := by
  simp only [SlispCompiler.Wasm.load32,frame address (by omega),frame (address+1) (by omega),
    frame (address+2) (by omega),frame (address+3) (by omega)]

/-- The scanner retains an existing spelling and its terminating NUL below scratch. -/
theorem NameStored.afterScan {m m' : Memory} {scratch offset : Nat} {name : List X86.Byte}
    (stored : NameStored m offset name) (frame : ScanPreserves m m' scratch)
    (below : offset+name.length<scratch) : NameStored m' offset name := by
  refine ⟨?_,?_⟩
  · intro i byte found
    have bound:=(List.getElem?_eq_some_iff.mp found).1
    rw [frame (offset+i) (by omega)]; exact stored.bytes i byte found
  · rw [frame (offset+name.length) below]; exact stored.nul

/-- Scanner scratch writes retain the ordered builtin pointer table and spellings. -/
theorem InternNamesStored.afterScan {m m' : Memory} {scratch start : Nat}
    {records : List (Nat × List X86.Byte)} (stored : InternNamesStored m start records)
    (frame : ScanPreserves m m' scratch) (table : 32768+4*(start+records.length)≤scratch)
    (below : ∀ (j offset : Nat) (name : List X86.Byte), records[j]?=some (offset,name) → offset+name.length<scratch) :
    InternNamesStored m' start records := by
  refine ⟨?_,?_⟩
  · intro j offset name found
    have bound:=(List.getElem?_eq_some_iff.mp found).1
    rw [frame.load32 (32768+4*(start+j)) (by omega)]
    exact stored.pointers j offset name found
  · intro j offset name found
    obtain ⟨nameStored,nonzero,atom⟩:=stored.names j offset name found
    exact ⟨nameStored.afterScan frame (below j offset name found),nonzero,atom⟩

/-- Source-record induction retains every dynamic spelling after an arbitrary complete scan. -/
theorem InternDynamicStored.afterScan {m m' : Memory} {scratch offset finish : Nat}
    {records : List (Nat × List X86.Byte)} (stored : InternDynamicStored m offset finish records)
    (frame : ScanPreserves m m' scratch) (below : finish≤scratch) :
    InternDynamicStored m' offset finish records := by
  induction stored with
  | nil offset => exact .nil _
  | cons offset finish name records nameStored nonzero atom tail ih =>
    have lower:=tail.lower
    exact .cons offset finish name records (nameStored.afterScan frame (by omega)) nonzero atom (ih below)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ensuredMemory_length_mono
#print axioms SectorLisp.WasmBridge.scan_prepared_length_mono
#print axioms SectorLisp.WasmBridge.ScanPreserves.load32
#print axioms SectorLisp.WasmBridge.NameStored.afterScan
#print axioms SectorLisp.WasmBridge.InternNamesStored.afterScan
#print axioms SectorLisp.WasmBridge.InternDynamicStored.afterScan
