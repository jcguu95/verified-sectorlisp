import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImageEvalApplyPrefixEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullCompile_eval_apply_prefix_cpu {text : String} {image : Image} {st : State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 435) :
    RuntimeCore.Steps 3 st (evalApplyPrep3 st) ∧ (evalApplyPrep3 st).ip = 334 := by
  have step1 : RuntimeCore.Step st (evalApplyPrep1 st) :=
    fullImageConsOriginal_cpu_step (instruction := .xchgReg .ax .si) (length := 1)
      (fullCompile_evalApplyPrefix_originalWindow compiled runtime (offset := 435) (length := 1) (by decide) (by decide))
      cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have ip1 : (evalApplyPrep1 st).ip = 436 := by change st.ip+1 = 436;rw [entry];rfl
  have runtime1 : RuntimePatchesLoaded image (evalApplyPrep1 st) := runtime
  have cs1 : (evalApplyPrep1 st).segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have step2 : RuntimeCore.Step (evalApplyPrep1 st) (evalApplyPrep2 st) :=
    fullImageConsOriginal_cpu_step (instruction := .pop .ax) (length := 1)
      (fullCompile_evalApplyPrefix_originalWindow compiled runtime1 (offset := 436) (length := 1) (by decide) (by decide))
      cs1 ip1 (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have ip2 : (evalApplyPrep2 st).ip = 437 := by change st.ip+1+1 = 437;rw [entry];rfl
  have runtime2 : RuntimePatchesLoaded image (evalApplyPrep2 st) := runtime
  have cs2 : (evalApplyPrep2 st).segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have step3 : RuntimeCore.Step (evalApplyPrep2 st) (evalApplyPrep3 st) :=
    fullImageConsOriginal_cpu_step (instruction := .callRelative 65430) (length := 3)
      (fullCompile_evalApplyPrefix_originalWindow compiled runtime2 (offset := 437) (length := 3) (by decide) (by decide))
      cs2 ip2 (by decide) (by decide) (by intro suffix;rfl)
  refine ⟨.succ step1 (.succ step2 (.succ step3 (.zero _))),?_⟩
  change st.ip+1+1+3+65430 = 334;rw [entry];rfl

end SlispCompiler.Correctness
