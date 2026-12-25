import SlispCompiler.Correctness.FullImageGcCallerEventExecution
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual compiler-preserved448 POP/MOV/XCHG/CALL CPU execution. -/
theorem fullCompile_gcCall_cpu_steps {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=448) :
    RuntimeCore.Steps 4 st (gcCall4 st) := by
  have ip1 : (gcCall1 st).ip=449 := by change st.ip+1=449;rw [entry];rfl
  have ip2 : (gcCall2 st).ip=451 := by change (gcCall1 st).ip+2=451;rw [ip1];rfl
  have ip3 : (gcCall3 st).ip=452 := by change (gcCall2 st).ip+1=452;rw [ip2];rfl
  have step1 : RuntimeCore.Step st (gcCall1 st) :=
    fullImageConsOriginal_cpu_step (instruction:=.pop .dx) (length:=1)
      (fullCompile_gcCall_originalWindow compiled (st:=st) loaded (offset:=448) (by decide) (by decide))
      cs entry (by decide) (by decide) (by intro suffix;rfl)
  have step2 : RuntimeCore.Step (gcCall1 st) (gcCall2 st) :=
    fullImageConsOriginal_cpu_step (instruction:=.mov (.reg .si) (.reg .cx)) (length:=2)
      (fullCompile_gcCall_originalWindow compiled (st:=(gcCall1 st)) loaded (offset:=449) (by decide) (by decide))
      cs ip1 (by decide) (by decide) (by intro suffix;rfl)
  have step3 : RuntimeCore.Step (gcCall2 st) (gcCall3 st) :=
    fullImageConsOriginal_cpu_step (instruction:=.xchgReg .ax .di) (length:=1)
      (fullCompile_gcCall_originalWindow compiled (st:=(gcCall2 st)) loaded (offset:=451) (by decide) (by decide))
      cs ip2 (by decide) (by decide) (by intro suffix;rfl)
  have step4 : RuntimeCore.Step (gcCall3 st) (gcCall4 st) :=
    fullImageConsOriginal_cpu_step (instruction:=.callRelative 0xff69) (length:=3)
      (fullCompile_gcCall_originalWindow compiled (st:=(gcCall3 st)) loaded (offset:=452) (by decide) (by decide))
      cs ip3 (by decide) (by decide) (by intro suffix;rfl)
  exact .succ step1 (.succ step2 (.succ step3 (.succ step4 (.zero _))))
end SlispCompiler.Correctness
