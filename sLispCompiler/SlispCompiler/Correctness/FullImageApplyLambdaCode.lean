import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.ApplyLambda

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_applyLambda_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 338 ≤ index) (upper : index < 344) :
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

/-- Compiler patch provenance preserves raw338 through343. -/
theorem fullCompile_applyLambda_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 338 ≤ offset) (upper : offset+length ≤ 344) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_applyLambda_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


/-- Every actual anonymous prefix site has compiler/runtime provenance. -/
theorem fullCompile_apply_lambda_site_core {text : String} {image : Image} {st : State}
    (site : ApplyLambdaSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image st) (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (applyLambdaSiteOffset site)) :
    ArchitectureCore.Step st (FullCore.execute (applyLambdaSiteInstruction site) (applyLambdaSiteLength site) st) := by
  cases site with
  | function =>
    exact fullImageGcOriginal_core_step (instruction := .xchgReg .ax .di)
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 338) (length := 1)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  | tail =>
    exact fullImageGcOriginal_core_step (instruction := .mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩))
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 339) (length := 2)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  | save =>
    exact fullImageGcOriginal_core_step (instruction := .push (.reg .di))
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 341) (length := 1)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  | parameters =>
    exact fullImageGcOriginal_core_step (instruction := .mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩))
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 342) (length := 2)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)

end SlispCompiler.Correctness
