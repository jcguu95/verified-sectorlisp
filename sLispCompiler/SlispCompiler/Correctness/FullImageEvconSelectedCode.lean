import SlispCompiler.Correctness.FullImageEvalCellHeaderCpu
import SlispCompiler.Correctness.FullImageBackwardBranchFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem buildRuntime_evconSelected_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 402 ≤ index) (upper : index < 404) :
    runtime[index]? = (SectorLisp.X86.Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_evconSelected_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 402 ≤ index) (upper : index < 404) :
    runtime[index]? = some (SectorLisp.X86.binaryByte index) := by
  rw [buildRuntime_evconSelected_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < SectorLisp.X86.Binary.bytes.length := by
    rw [SectorLisp.X86.Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [SectorLisp.X86.binaryByte, selected]

/-- Successful compilation plus the actual patched-runtime loader invariant
    expose exactly the unpatched 402..389 selected PUSH bytes. -/
theorem fullCompile_evconSelected_originalWindow {text : String}
    {image : Image} {machine : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 402 2 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 402 ≤ 402+i ∧ 402+i < 404 := by omega
  have selected := buildRuntime_evconSelected_value built
    indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[402+i]? =
      some (SectorLisp.X86.binaryByte (402+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (SectorLisp.X86.binaryByte (402+i),402+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (402+i,BitVec.ofNat 8 (SectorLisp.X86.binaryByte (402+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(SectorLisp.X86.binaryByte (402+i),402+i),zipped,rfl⟩
  exact loaded (402+i) (BitVec.ofNat 8 (SectorLisp.X86.binaryByte (402+i))) member

end SlispCompiler.Correctness
