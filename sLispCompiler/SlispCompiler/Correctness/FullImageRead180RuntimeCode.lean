import SlispCompiler.Correctness.FullImageApplyDispatchCode
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual READ180 compiler byte provenance. Aided by Muse Spark and Codex. -/
private theorem read180_value {labels : List (Nat × Nat)} {runtime : Array Nat}
    (built : Full.buildRuntime labels=.ok runtime) {index : Nat} (lower : 180≤index) (upper : index<182) :
    runtime[index]?=some (binaryByte index) := by
  have framed : runtime[index]?=(Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h <;> simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take]
  simp only [show index<471 by omega,↓reduceIte]
  have bound : index<Binary.bytes.length := by rw [Binary.size];omega
  have selected := List.getElem?_eq_getElem bound
  rw [selected]
  simp [binaryByte,selected]
theorem fullCompile_read180_runtime_window {text : String} {image : Image} {machine : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 180 2 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := read180_value built (index := 180+i) (by omega) (by omega)
  have listSelected : runtime.toList[180+i]?=some (binaryByte (180+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (180+i),180+i)∈runtime.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (180+i) (BitVec.ofNat 8 (binaryByte (180+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read180_runtime_window
