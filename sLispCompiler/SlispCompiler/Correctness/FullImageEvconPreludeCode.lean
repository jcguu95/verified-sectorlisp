import SlispCompiler.Correctness.FullImageEvalCellHeaderCpu
import SlispCompiler.Correctness.FullImageBackwardBranchFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem buildRuntime_evconPrelude_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 390 ≤ index) (upper : index < 397) :
    runtime[index]? = (SectorLisp.X86.Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_evconPrelude_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 390 ≤ index) (upper : index < 397) :
    runtime[index]? = some (SectorLisp.X86.binaryByte index) := by
  rw [buildRuntime_evconPrelude_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < SectorLisp.X86.Binary.bytes.length := by
    rw [SectorLisp.X86.Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [SectorLisp.X86.binaryByte, selected]

/-- Successful compilation plus the actual patched-runtime loader invariant
    expose exactly the unpatched 390..396 predicate prelude bytes. -/
theorem fullCompile_evconPrelude_originalWindow {text : String}
    {image : Image} {machine : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 390 7 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 390 ≤ 390+i ∧ 390+i < 397 := by omega
  have selected := buildRuntime_evconPrelude_value built
    indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[390+i]? =
      some (SectorLisp.X86.binaryByte (390+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (SectorLisp.X86.binaryByte (390+i),390+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (390+i,BitVec.ofNat 8 (SectorLisp.X86.binaryByte (390+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(SectorLisp.X86.binaryByte (390+i),390+i),zipped,rfl⟩
  exact loaded (390+i) (BitVec.ofNat 8 (SectorLisp.X86.binaryByte (390+i))) member

end SlispCompiler.Correctness
