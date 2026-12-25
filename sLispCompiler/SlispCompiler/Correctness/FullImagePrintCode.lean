import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SectorLisp.X86.BuiltinMachine

/- Actual149..169 PRINT entry bytes survive compiler patches;170 starts native label10.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_print_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 149 ≤ index) (upper : index < 170) :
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

/-- Compiler patch provenance preserves raw149 through169. -/
theorem fullCompile_print_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 149 ≤ offset) (upper : offset+length ≤ 170) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_print_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


end SlispCompiler.Correctness
