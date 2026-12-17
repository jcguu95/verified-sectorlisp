import SlispCompiler.Correctness.Contract

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-! Register and segment facts for the exact executable loader.  Memory-byte
facts are proved separately because they require the compiler's disjointness
invariants. -/

theorem loadImage_ip (image : Image) :
    (loadImage image).ip = BitVec.ofNat 16 image.entry := by
  simp [loadImage]

theorem loadImage_cs (image : Image) :
    (loadImage image).segments .cs = BitVec.ofNat 16 image.executionSegment := by
  simp [loadImage]

theorem loadImage_ds (image : Image) :
    (loadImage image).segments .ds = BitVec.ofNat 16 image.layout.segment := by
  simp [loadImage]

theorem loadImage_sp (image : Image) :
    (loadImage image).regs .sp = BitVec.ofNat 16 image.layout.stackTop := by
  simp [loadImage]

theorem loadImage_cx (image : Image) :
    (loadImage image).regs .cx = encodePtr (.cell image.initialHeap.size) := by
  rw [← pointerWord_encoded]
  simp [loadImage]

theorem loadImage_dx (image : Image) :
    (loadImage image).regs .dx = encodePtr image.initialEnvironment := by
  rw [← pointerWord_encoded]
  simp [loadImage]

theorem loadBiosImage_registers (image : Image) :
    (loadBiosImage image).ip = BitVec.ofNat 16 image.entry ∧
    (loadBiosImage image).segments .cs = BitVec.ofNat 16 image.executionSegment ∧
    (loadBiosImage image).segments .ds = BitVec.ofNat 16 image.layout.segment ∧
    (loadBiosImage image).regs .sp = BitVec.ofNat 16 image.layout.stackTop ∧
    (loadBiosImage image).regs .cx = encodePtr (.cell image.initialHeap.size) ∧
    (loadBiosImage image).regs .dx = encodePtr image.initialEnvironment := by
  simp [loadBiosImage,loadImage,setMemory,pointerWord_encoded]

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.pointerWord_encoded
#print axioms SlispCompiler.Correctness.loadBiosImage_registers
