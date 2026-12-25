import SlispCompiler.Correctness.FullImageNativeDispatchSearch

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

/-- Successful full compilation itself excludes wrapping any static pointer. -/
theorem fullCompile_initial_heap_word_capacity {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    image.initialHeap.size<8192 := by
  have bound := fullCompile_heapCapacity compiled
  rw [fullCompile_heap_layout compiled] at bound
  simp only [pointerWord] at bound
  omega

/-- Every low-half source atom, including nil, is absent from the actual full
compiler dispatch. No caller-supplied search success/failure history is needed. -/
theorem fullCompile_native_atom_dispatch_miss {text : String} {image : Image} {value : Word}
    (compiled : Full.compile text=.ok image) (atom : value.toNat<32768) :
    fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size) value=none := by
  cases selected : fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size) value with
  | none => rfl
  | some node =>
    obtain ⟨member,equal⟩ := fullImage_native_word_search_found selected
    have bounded := fullCompile_initial_heap_word_capacity compiled
    have inside := List.mem_range.mp member
    have numeric := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat] at numeric
    omega

end SlispCompiler.Correctness
