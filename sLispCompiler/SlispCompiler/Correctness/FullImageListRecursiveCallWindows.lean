import SlispCompiler.Correctness.FullImageListBranch
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- The original patched runtime retains295 CALL185,298 PUSH AX,299 CALL288
   and302 join. No frozen initial RAM premise. Aided by Muse Spark and Codex. -/
theorem buildRuntime_listRecursiveCall_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 295 ≤ index) (upper : index < 304) :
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

theorem fullCompile_listRecursiveCall_originalWindow {text : String}
    {image : Image} {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 295 9 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ :=
    fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_listRecursiveCall_value built
    (index := 295+i) (by omega) (by omega)
  have listSelected : runtime.toList[295+i]? =
      some (binaryByte (295+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (295+i),295+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (295+i) (BitVec.ofNat 8 (binaryByte (295+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildRuntime_listRecursiveCall_value
#print axioms SlispCompiler.Correctness.fullCompile_listRecursiveCall_originalWindow
