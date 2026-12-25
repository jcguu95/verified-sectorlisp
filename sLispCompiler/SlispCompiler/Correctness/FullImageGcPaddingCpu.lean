import SlispCompiler.Correctness.FullImageGcPadding7Events
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Compiler-preserved padding bytes, without legacy full runtime loading. -/
theorem fullCompile_gc_padding_site_cpu {text : String} {image : Image} {st : State}
    (site : EvalGcPaddingSite) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (evalGcPaddingOffset site)) :
    RuntimeCore.Step st (RuntimeCore.execute false (evalGcPaddingInstruction site) (evalGcPaddingLength site) st) := by
  have window := fullCompile_gcPadding_originalWindow compiled runtime
    (offset:=evalGcPaddingOffset site) (length:=evalGcPaddingLength site) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by cases site <;> decide)
    (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := eval_gc_padding_certificate site ((fetch st).drop (evalGcPaddingLength site))
  rw [←consumed,List.take_append_drop] at decoded
  exact ⟨false,by simp only [RuntimeCore.stepWithAuxiliary,decoded];rfl⟩
/-- Seven actual CPU instructions at440..447, preserving arbitrary initial RAM. -/
theorem fullCompile_gc_padding7_cpu {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=440) :
    RuntimeCore.Steps 7 st (evalGcPadding7 st) := by
  have step1 := fullCompile_gc_padding_site_cpu .nop0 compiled (st:=st) runtime cs entry
  have ip1 : (evalGcPadding1 st).ip=441 := by change st.ip+1=441;rw [entry];rfl
  have step2 := fullCompile_gc_padding_site_cpu .nop1 compiled (st:=(evalGcPadding1 st)) runtime cs ip1
  have ip2 : (evalGcPadding2 st).ip=442 := by change st.ip+1+1=442;rw [entry];rfl
  have step3 := fullCompile_gc_padding_site_cpu .nop2 compiled (st:=(evalGcPadding2 st)) runtime cs ip2
  have ip3 : (evalGcPadding3 st).ip=443 := by change st.ip+1+1+1=443;rw [entry];rfl
  have step4 := fullCompile_gc_padding_site_cpu .nop3 compiled (st:=(evalGcPadding3 st)) runtime cs ip3
  have ip4 : (evalGcPadding4 st).ip=444 := by change st.ip+1+1+1+1=444;rw [entry];rfl
  have step5 := fullCompile_gc_padding_site_cpu .nop4 compiled (st:=(evalGcPadding4 st)) runtime cs ip4
  have ip5 : (evalGcPadding5 st).ip=445 := by change st.ip+1+1+1+1+1=445;rw [entry];rfl
  have step6 := fullCompile_gc_padding_site_cpu .nop5 compiled (st:=(evalGcPadding5 st)) runtime cs ip5
  have ip6 : (evalGcPadding6 st).ip=446 := by change st.ip+1+1+1+1+1+1=446;rw [entry];rfl
  have step7 := fullCompile_gc_padding_site_cpu .adjustDl compiled (st:=(evalGcPadding6 st)) runtime cs ip6
  exact .succ step1 (.succ step2 (.succ step3 (.succ step4 (.succ step5 (.succ step6 (.succ step7 (.zero _)))))))
end SlispCompiler.Correctness
