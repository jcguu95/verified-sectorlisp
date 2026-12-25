import SlispCompiler.Correctness.FullImageEvlisDispatch223
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
/-- The Evlis return suffix is outside every compiler runtime patch site. -/
theorem buildRuntime_evlisReturn_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 249 ≤ index) (upper : index < 251) :
    runtime[index]? = some (binaryByte index) := by
  have framed : runtime[index]? =
      (Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;>
      simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index < 471 by omega,↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_evlisReturn_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 249 2 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_evlisReturn_value built
    (index := 249+i) (by omega) (by omega)
  have listSelected : runtime.toList[249+i]? =
      some (binaryByte (249+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (249+i),249+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (249+i) (BitVec.ofNat 8 (binaryByte (249+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


end SlispCompiler.Correctness
