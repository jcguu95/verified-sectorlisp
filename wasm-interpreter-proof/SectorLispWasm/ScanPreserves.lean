import SectorLispWasm.ScanSource

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Scanner scratch writes preserve every existing byte below the scratch base. -/
def ScanPreserves (m m' : Memory) (scratch : Nat) : Prop :=
  ∀ address, address<scratch → memoryView m'.data address=memoryView m.data address

theorem ScanPreserves.refl (m : Memory) (scratch : Nat) : ScanPreserves m m scratch := fun _ _=>rfl

theorem ScanPreserves.trans {m m' m'' : Memory} {scratch : Nat}
    (first : ScanPreserves m m' scratch) (second : ScanPreserves m' m'' scratch) : ScanPreserves m m'' scratch :=
  fun address below=>(second address below).trans (first address below)

/-- Both original append branches preserve the entire lower memory region. -/
theorem ScanPreserves.prepared (bounds : ScanBounds) (m : Memory) (token : List X86.Byte) (pending : X86.Byte)
    (memory : ScanMemory bounds m) (fits : token.length≤bounds.maxToken) :
    ScanPreserves m (scanPreparedMemory m bounds.scratch token pending) bounds.scratch := by
  unfold scanPreparedMemory
  split
  · exact ScanPreserves.refl _ _
  · obtain ⟨old,whole,_⟩:=memory.pages
    have finishNat:=bounds.end_nat token.length fits
    have start : (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 token.length).toNat=bounds.scratch+token.length := by
      have a : (BitVec.ofNat 32 bounds.scratch).toNat=bounds.scratch := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
      have n : (BitVec.ofNat 32 token.length).toNat=token.length := Nat.mod_eq_of_lt (by have h:=bounds.addressBound; omega)
      have h:=scan_append_address_bounds (BitVec.ofNat 32 bounds.scratch) (BitVec.ofNat 32 token.length)
        (by rw [a,n]; have h:=bounds.addressBound; omega)
      rw [h.1,a,n]
    have room : (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 token.length).toNat+1≤
        lengthMem (ensuredMemory m (BitVec.ofNat 32 bounds.scratch+BitVec.ofNat 32 token.length+1)) := by
      rw [start,←finishNat]; exact ensuredMemory_covers m _ old whole
    intro address below
    unfold scratchAppendMemory
    rw [byteMemory_view _ _ _ room,ensuredMemory_view]
    dsimp only
    rw [start,if_neg (show address≠bounds.scratch+token.length by omega)]

/-- Lower-region byte preservation retains every fully represented physical heap cell below scratch. -/
theorem ScanPreserves.heap {m m' : Memory} {scratch next : Nat} {heap : SectorLisp.Heap}
    (frame : ScanPreserves m m' scratch) (stored : HeapStored heap next (memoryView m.data))
    (below : ∀ index, index<next → cellAddress index+8≤scratch) :
    HeapStored heap next (memoryView m'.data) := by
  have load (address : Nat) (fits : address+4≤scratch) : load32 (memoryView m'.data) address=load32 (memoryView m.data) address := by
    simp only [load32,frame address (by omega),frame (address+1) (by omega),
      frame (address+2) (by omega),frame (address+3) (by omega)]
  intro index allocated
  obtain ⟨head,tail,found,car,cdr⟩:=stored index allocated
  have fits:=below index allocated
  refine ⟨head,tail,found,?_,?_⟩
  · rw [load _ (by omega)]; exact car
  · rw [load _ (by omega)]; exact cdr

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanPreserves.refl
#print axioms SectorLisp.WasmBridge.ScanPreserves.trans
#print axioms SectorLisp.WasmBridge.ScanPreserves.prepared
#print axioms SectorLisp.WasmBridge.ScanPreserves.heap
