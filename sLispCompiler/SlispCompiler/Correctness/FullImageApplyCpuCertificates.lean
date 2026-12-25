import SlispCompiler.Correctness.FullImageApplyDispatchCode
import SlispCompiler.Correctness.FullImageApplyLambdaCode
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
theorem fullCompile_apply_dispatch_site_cpu {text : String} {image : Image} {st : State}
    (site : ApplyDispatchSite) (auxiliary : Bool)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (applyDispatchSiteOffset site)) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (applyDispatchSiteInstruction site) 2 st) := by
  have window := fullCompile_applyDispatch_originalWindow compiled runtime
    (offset := applyDispatchSiteOffset site) (length := 2) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by decide) (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := apply_dispatch_site_certificate site ((fetch st).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

theorem fullCompile_apply_lambda_site_cpu {text : String} {image : Image} {st : State}
    (site : ApplyLambdaSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image st) (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (applyLambdaSiteOffset site)) :
    RuntimeCore.Step st (FullCore.execute (applyLambdaSiteInstruction site) (applyLambdaSiteLength site) st) := by
  cases site with
  | function =>
    exact fullImageConsOriginal_cpu_step (instruction := .xchgReg .ax .di)
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 338) (length := 1)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  | tail =>
    exact fullImageConsOriginal_cpu_step (instruction := .mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩))
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 339) (length := 2)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  | save =>
    exact fullImageConsOriginal_cpu_step (instruction := .push (.reg .di))
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 341) (length := 1)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  | parameters =>
    exact fullImageConsOriginal_cpu_step (instruction := .mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩))
      (fullCompile_applyLambda_originalWindow compiled runtime (offset := 342) (length := 2)
        (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)

end SlispCompiler.Correctness
