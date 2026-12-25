import SlispCompiler.Correctness.FullRuntimeOriginalWindow
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Exact original READ CMP/JE bytes survive all seven compiler patches.
Only this four-byte window is transported; global original-code loading
is not inferred. Aided by Muse Spark and Codex. -/
/-- All seven full-image patches leave the READ dispatch interval185…188
untouched. -/
theorem buildRuntime_readDispatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 185 ≤ index) (upper : index < 189) :
    runtime[index]? = (Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_readDispatch_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 185 ≤ index) (upper : index < 189) :
    runtime[index]? = some (binaryByte index) := by
  rw [buildRuntime_readDispatch_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte, selected]

/-- Successful full compilation and its actual loaded runtime expose the
complete original READ dispatch window, without claiming untouched bytes at any
patched entry. -/
theorem fullCompile_readDispatch_originalWindow {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 185 4 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 185 ≤ 185+i ∧ 185+i < 189 := by omega
  have selected := buildRuntime_readDispatch_value built indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[185+i]? = some (binaryByte (185+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (185+i),185+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (185+i,BitVec.ofNat 8 (binaryByte (185+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(binaryByte (185+i),185+i),zipped,rfl⟩
  exact loaded (185+i) (BitVec.ofNat 8 (binaryByte (185+i))) member

theorem fullCompile_readDispatch_fetch_prefix {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip=185) :
    (fetch machine).take 4=[0x3c,0x28,0x74,0x63] := by
  have fetched := fetch_runtimeOriginalWindow_prefix
    (fullCompile_readDispatch_originalWindow compiled loaded) cs ip
    (by decide) (by rw [Binary.size];decide)
  have bytes : (List.range 4).map (fun i => binaryByte (185+i))=[0x3c,0x28,0x74,0x63] := by decide
  rw [bytes] at fetched
  exact fetched
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildRuntime_readDispatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntime_readDispatch_value
#print axioms SlispCompiler.Correctness.fullCompile_readDispatch_originalWindow
#print axioms SlispCompiler.Correctness.fullCompile_readDispatch_fetch_prefix
