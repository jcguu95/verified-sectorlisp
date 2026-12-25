import SlispCompiler.Correctness.FullImageGcFinishEntryEvents
import SlispCompiler.Correctness.FullImageGcAdjustSuffixEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual compiler image 320 CPU certificate. -/
theorem fullCompile_gc_finish_pop_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 320) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.pop .di) 1 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcFinish_originalWindow compiled runtime).subwindow
      (skip := 0) (kept := 1) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- Actual compiler image 321 CPU certificate. -/
theorem fullCompile_gc_finish_call_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 321) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.callRelative 0xffac) 3 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcFinish_originalWindow compiled runtime).subwindow
      (skip := 1) (kept := 3) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- Actual compiler image 324 CPU certificate. -/
theorem fullCompile_gc_adjust_sub_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 324) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.alu .sub (.reg .ax) (.reg .si)) 2 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcAdjust_originalWindow compiled runtime).subwindow
      (skip := 0) (kept := 2) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- Actual compiler image 326 CPU certificate. -/
theorem fullCompile_gc_adjust_add_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 326) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.alu .add (.reg .ax) (.reg .dx)) 2 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcAdjust_originalWindow compiled runtime).subwindow
      (skip := 2) (kept := 2) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
end SlispCompiler.Correctness
