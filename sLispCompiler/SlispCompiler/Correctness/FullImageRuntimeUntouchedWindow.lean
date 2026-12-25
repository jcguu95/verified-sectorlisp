import SlispCompiler.Correctness.FullImageReadCallEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- A common provenance interface for any runtime range disjoint from the
   actual seven compiler patch payloads; no restored historical build is an
   input. Aided by Muse Spark and Codex. -/
def FullImageRuntimeUntouched (start length : Nat) : Prop :=
  ∀ i, i<length → ∀ offset size label,
    (offset,size,label) ∈ ([(409,6,4),(240,6,6),(304,4,7),(288,3,8),(86,4,9),(170,4,10),(189,3,12)] : List (Nat × Nat × Nat)) →
    start+i<offset ∨ offset+(3+(size-3))≤start+i

theorem fullCompile_runtime_untouched_window {text : String} {image : Image} {machine : State} {start length : Nat}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image machine)
    (bound : start+length≤471) (separate : FullImageRuntimeUntouched start length) :
    RuntimeOriginalWindowLoaded image machine start length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have framed : runtime[start+i]?=(Binary.bytes.take 471).toArray[start+i]? := by
    unfold Full.buildRuntime at built
    exact patchRuntime_getElem?_frame built (separate i inside)
  have selected : runtime[start+i]?=some (binaryByte (start+i)) := by
    rw [framed]
    simp only [List.getElem?_toArray,List.getElem?_take]
    simp only [show start+i<471 by omega,↓reduceIte]
    have binaryBound : start+i<Binary.bytes.length := by rw [Binary.size];omega
    have actual := List.getElem?_eq_getElem binaryBound
    rw [actual]
    simp [binaryByte,actual]
  have listSelected : runtime.toList[start+i]?=some (binaryByte (start+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (binaryByte (start+i),start+i)∈runtime.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (start+i) (BitVec.ofNat 8 (binaryByte (start+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

theorem fullCompile_list_join_pop_untouched_windows {text : String} {image : Image} {machine : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 302 2 ∧ RuntimeOriginalWindowLoaded image machine 239 1 := by
  constructor
  · apply fullCompile_runtime_untouched_window compiled loaded (by decide)
    intro i inside offset size label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h <;> simp_all <;> omega
  · apply fullCompile_runtime_untouched_window compiled loaded (by decide)
    intro i inside offset size label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h <;> simp_all <;> omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_runtime_untouched_window
#print axioms SlispCompiler.Correctness.fullCompile_list_join_pop_untouched_windows
