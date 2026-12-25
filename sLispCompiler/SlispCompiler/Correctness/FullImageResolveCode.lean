import SlispCompiler.Correctness.FullImageNativeCallExecutionResourceBiosEvents
import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.BuiltinHeader

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_resolve_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 329 ≤ index) (upper : index < 334) :
    runtime[index]?=some (binaryByte index) := by
  have framed : runtime[index]?=(Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;> simp_all <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take,
    show index<471 by omega,↓reduceIte]
  have binaryBound : index<Binary.bytes.length := by rw [Binary.size]; omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

/-- Compiler patch provenance preserves raw329 through333. -/
theorem fullCompile_resolve_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 329 ≤ offset) (upper : offset+length ≤ 334) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_resolve_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


/-- The literal CALL330 displacement41 and real return333 are compiler outputs. -/
theorem fullCompile_resolve_call_loaded {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image st) :
    NativeSourceLiteralLoaded image st 330 ([0xe8]++relativeBytes 374 333) := by
  have window := fullCompile_resolve_originalWindow compiled loaded (offset:=330) (length:=3) (by decide) (by decide)
  intro i byte member
  have actual : ([0xe8]++relativeBytes 374 333).map (BitVec.ofNat 8)=[0xe8,41,0] := by decide
  rw [actual] at member
  have bound : i<3 := by
    have h := List.getElem?_eq_some_iff.mp member
    obtain ⟨h,_⟩ := h
    simpa using h
  have bytes : BitVec.ofNat 8 (binaryByte (330+i))=byte := by
    have casesI : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases casesI with h | h | h <;> subst i <;> simp only [List.getElem?_cons_zero,List.getElem?_cons_succ] at member <;> cases member <;> rfl
  rw [← bytes]
  exact window i bound
end SlispCompiler.Correctness
