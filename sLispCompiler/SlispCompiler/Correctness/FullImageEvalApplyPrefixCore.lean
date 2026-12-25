import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.EvalApplyFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_evalApplyPrefix_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 435 ≤ index) (upper : index < 440) :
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

/-- Compiler patch provenance preserves raw435 through439. -/
theorem fullCompile_evalApplyPrefix_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 435 ≤ offset) (upper : offset+length ≤ 440) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_evalApplyPrefix_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


/-- The actual full-image435 XCHG AX,SI,436 POP AX and437 CALL334 have
compiler byte provenance and one exact three-step Core endpoint. No historical
RuntimeCodeLoaded or expected successful prefix is supplied. -/
theorem fullCompile_eval_apply_prefix_core {text : String} {image : Image} {st : State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 435) :
    ArchitectureCore.Steps 3 st (evalApplyPrep3 st) ∧ (evalApplyPrep3 st).ip = 334 := by
  have step1 : ArchitectureCore.Step st (evalApplyPrep1 st) :=
    fullImageGcOriginal_core_step (instruction := .xchgReg .ax .si) (length := 1)
      (fullCompile_evalApplyPrefix_originalWindow compiled runtime (offset := 435) (length := 1) (by decide) (by decide))
      cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have ip1 : (evalApplyPrep1 st).ip = 436 := by change st.ip+1 = 436;rw [entry];rfl
  have runtime1 : RuntimePatchesLoaded image (evalApplyPrep1 st) := runtime
  have cs1 : (evalApplyPrep1 st).segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have step2 : ArchitectureCore.Step (evalApplyPrep1 st) (evalApplyPrep2 st) :=
    fullImageGcOriginal_core_step (instruction := .pop .ax) (length := 1)
      (fullCompile_evalApplyPrefix_originalWindow compiled runtime1 (offset := 436) (length := 1) (by decide) (by decide))
      cs1 ip1 (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have ip2 : (evalApplyPrep2 st).ip = 437 := by change st.ip+1+1 = 437;rw [entry];rfl
  have runtime2 : RuntimePatchesLoaded image (evalApplyPrep2 st) := runtime
  have cs2 : (evalApplyPrep2 st).segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have step3 : ArchitectureCore.Step (evalApplyPrep2 st) (evalApplyPrep3 st) :=
    fullImageGcOriginal_core_step (instruction := .callRelative 65430) (length := 3)
      (fullCompile_evalApplyPrefix_originalWindow compiled runtime2 (offset := 437) (length := 3) (by decide) (by decide))
      cs2 ip2 (by decide) (by decide) (by intro suffix;rfl)
  refine ⟨.succ step1 (.succ step2 (.succ step3 (.zero _))),?_⟩
  change st.ip+1+1+3+65430 = 334;rw [entry];rfl

end SlispCompiler.Correctness
