import SlispCompiler.Correctness.FullImageCompilerInitialSymbolScan
import SlispCompiler.Correctness.FullCompileInitialPointerBounds
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000

/- Materialized source cells are the actual loader's four little-endian
   writes. Derive the full initial MachineHeap without a supplied memory
   representation or execution history. Aided by Muse Spark and Codex. -/
theorem heapDataBytes_cell_bytes {heap : Array Cell} {index : Nat} {car cdr : Ptr}
    (cell : heap[index]?=some (car,cdr)) :
    (32768+4*index,BitVec.ofNat 8 (pointerWord car%256))∈Full.heapDataBytes 32768 heap ∧
    (32768+4*index+1,BitVec.ofNat 8 (pointerWord car/256%256))∈Full.heapDataBytes 32768 heap ∧
    (32768+4*index+2,BitVec.ofNat 8 (pointerWord cdr%256))∈Full.heapDataBytes 32768 heap ∧
    (32768+4*index+3,BitVec.ofNat 8 (pointerWord cdr/256%256))∈Full.heapDataBytes 32768 heap := by
  have member : ((car,cdr),index)∈heap.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using cell)
  have inside : ∀ write,write∈fullHeapCellWrites 32768 index (car,cdr) → write∈Full.heapDataBytes 32768 heap := by
    intro write written
    rw [heapDataBytes_eq_fullHeapWrites]
    apply List.mem_flatten.mpr
    exact ⟨_,List.mem_map.mpr ⟨((car,cdr),index),member,rfl⟩,written⟩
  constructor
  · apply inside;simp [fullHeapCellWrites,wordBytes]
  constructor
  · apply inside;simp [fullHeapCellWrites,wordBytes]
  constructor
  · apply inside;simp [fullHeapCellWrites,wordBytes]
  · apply inside;simp [fullHeapCellWrites,wordBytes]

theorem fullCompile_initial_heap_data_retained
    {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    ∀ write,write∈Full.heapDataBytes 32768 image.initialHeap → write∈image.dataBytes := by
  obtain ⟨prepared,table,program,writes,_preparedResult,imageResult,_chain,_symbols,_original,_written,data,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have shape := compileImage_shape imageResult
  intro write member
  rw [compileImage_dataShape imageResult,data]
  rw [shape.2.2.2.2.1] at member
  simp only [List.mem_append]
  exact Or.inl (Or.inr (Or.inr member))

theorem compiler_loaded_data_word
    {image : Image} {machine : State} {offset value : Nat}
    (loaded : DataBytesLoaded image machine)
    (ds : machine.segments .ds=BitVec.ofNat 16 image.layout.segment)
    (segment : image.layout.segment=0x7c0) (bound : offset+1<65536)
    (low : (offset,BitVec.ofNat 8 (value%256))∈image.dataBytes)
    (high : (offset+1,BitVec.ofNat 8 (value/256%256))∈image.dataBytes) :
    loadWord machine .ds (BitVec.ofNat 16 offset)=BitVec.ofNat 16 value := by
  have lowMemory := loaded _ _ low
  have highMemory := loaded _ _ high
  have next : physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)+1=
      physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 (offset+1)) := by
    rw [segment]
    apply BitVec.eq_of_toNat_eq
    change ((31744+offset%65536)%1048576+1)%1048576=(31744+(offset+1)%65536)%1048576
    rw [Nat.mod_eq_of_lt (show offset<65536 by omega),
      Nat.mod_eq_of_lt (show offset+1<65536 by omega)]
    rw [Nat.mod_eq_of_lt (show 31744+offset<1048576 by omega),
      Nat.mod_eq_of_lt (show 31744+offset+1<1048576 by omega),
      Nat.mod_eq_of_lt (show 31744+(offset+1)<1048576 by omega)]
    omega
  unfold loadWord read16
  rw [ds,next,lowMemory,highMemory]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem fullCompile_initial_machine_heap
    {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    MachineHeap (loadBiosImage image) (imageHeap image) image.initialHeap.size := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,_chain,_symbols,_original,_written,_data,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  have segment : image.layout.segment=0x7c0 := by rw [(compileImage_shape imageResult).1,layout]
  have capacity := fullCompile_initial_heap_word_capacity compiled
  have pointerBounds := fullCompile_initialPointers_bounded compiled
  have loaded := loadBiosImage_data image (fullCompile_loaderCertificate compiled).loaderInvariant
  have ds := (loadBiosImage_registers image).2.2.1
  refine ⟨by rw [ds,segment];rfl,capacity,(loadBiosImage_registers image).2.2.2.2.1,?_,?_,?_⟩
  · intro index car cdr cell
    exact (Array.getElem?_eq_some_iff.mp cell).1
  · intro index car cdr cell
    exact pointerBounds.2.2 car cdr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? cell))
  · intro index car cdr cell
    have indexBound : index<image.initialHeap.size := (Array.getElem?_eq_some_iff.mp cell).1
    obtain ⟨carLow,carHigh,cdrLow,cdrHigh⟩ := heapDataBytes_cell_bytes cell
    have kept := fullCompile_initial_heap_data_retained compiled
    have carWord := compiler_loaded_data_word loaded ds segment (offset:=32768+4*index) (by omega)
      (kept _ carLow) (kept _ carHigh)
    have cdrWord := compiler_loaded_data_word loaded ds segment (offset:=32768+4*index+2) (by omega)
      (kept _ cdrLow) (by simpa only [Nat.add_assoc] using kept _ cdrHigh)
    change loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 (32768+4*index))=encodePtr car ∧
      loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 (32768+4*index)+2)=encodePtr cdr
    have offsetAdd : BitVec.ofNat 16 (32768+4*index)+2=BitVec.ofNat 16 (32768+4*index+2) := by
      apply BitVec.eq_of_toNat_eq
      change ((32768+4*index)%65536+2)%65536=(32768+4*index+2)%65536
      omega
    rw [offsetAdd]
    exact ⟨carWord.trans (pointerWord_encoded car),cdrWord.trans (pointerWord_encoded cdr)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.heapDataBytes_cell_bytes
#print axioms SlispCompiler.Correctness.fullCompile_initial_heap_data_retained
#print axioms SlispCompiler.Correctness.compiler_loaded_data_word
#print axioms SlispCompiler.Correctness.fullCompile_initial_machine_heap
