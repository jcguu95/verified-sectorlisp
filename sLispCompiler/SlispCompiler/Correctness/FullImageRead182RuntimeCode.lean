import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual READ182 compiler byte provenance. Aided by Muse Spark and Codex. -/
private theorem read182_value {labels : List (Nat × Nat)} {runtime : Array Nat}
    (built : Full.buildRuntime labels=.ok runtime) {index : Nat} (lower : 182≤index) (upper : index<185) :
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
theorem fullCompile_read182_runtime_window {text : String} {image : Image} {machine : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 182 3 := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := read182_value built (index := 182+i) (by omega) (by omega)
  have listSelected : runtime.toList[182+i]?=some (binaryByte (182+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (182+i),182+i)∈runtime.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (182+i) (BitVec.ofNat 8 (binaryByte (182+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem fullCompile_read182_call_loaded {text : String} {image : Image} {machine : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image machine) :
    NativeSourceLiteralLoaded image machine 182 ([0xe8]++relativeBytes 86 185) := by
  have window := fullCompile_read182_runtime_window compiled loaded
  have bytes : (List.range 3).map (fun i => binaryByte (182+i))=[0xe8]++relativeBytes 86 185 := by decide
  intro i byte selected
  have picked : (((List.range 3).map (fun j => binaryByte (182+j))).map (BitVec.ofNat 8))[i]?=some byte := by
    rw [bytes];exact selected
  have inside : i<3 := by
    have valid := List.getElem?_eq_some_iff.1 picked
    simpa using valid.1
  have value : byte=BitVec.ofNat 8 (binaryByte (182+i)) := by
    simp only [List.getElem?_map] at picked
    rw [List.getElem?_eq_getElem (show i<(List.range 3).length by simpa using inside)] at picked
    simp only [List.getElem_range,Option.map_some,Option.some.injEq] at picked
    exact picked.symm
  rw [value]
  exact window i inside
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read182_runtime_window

#print axioms SlispCompiler.Correctness.fullCompile_read182_call_loaded
