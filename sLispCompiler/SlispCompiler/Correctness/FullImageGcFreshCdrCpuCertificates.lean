import SlispCompiler.Correctness.FullImageGcFreshChildEvents
import SlispCompiler.Correctness.FullImageGcCdrChildEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- CPU certificate fetched from the actual compiler-preserved 308 bytes. -/
theorem fullCompile_gc_fresh_push_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 308) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.push (.memory ⟨some .bx,some .di,0,.ds⟩)) 2 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcFresh_originalWindow compiled runtime).subwindow
      (skip := 0) (kept := 2) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- CPU certificate fetched from the actual compiler-preserved 310 bytes. -/
theorem fullCompile_gc_fresh_mov_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 310) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩)) 2 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcFresh_originalWindow compiled runtime).subwindow
      (skip := 2) (kept := 2) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- CPU certificate fetched from the actual compiler-preserved 312 bytes. -/
theorem fullCompile_gc_fresh_call_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 312) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.callRelative 0xfff5) 3 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcFresh_originalWindow compiled runtime).subwindow
      (skip := 4) (kept := 3) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- CPU certificate fetched from the actual compiler-preserved 315 bytes. -/
theorem fullCompile_gc_cdr_pop_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 315) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.pop .di) 1 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcCdr_originalWindow compiled runtime).subwindow
      (skip := 0) (kept := 1) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- CPU certificate fetched from the actual compiler-preserved 316 bytes. -/
theorem fullCompile_gc_cdr_push_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 316) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.push (.reg .ax)) 1 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcCdr_originalWindow compiled runtime).subwindow
      (skip := 1) (kept := 1) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
/-- CPU certificate fetched from the actual compiler-preserved 317 bytes. -/
theorem fullCompile_gc_cdr_call_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment) (entry : st.ip = 317) :
    RuntimeCore.Step st (SectorLisp.X86.execute (.callRelative 0xfff0) 3 st) := by
  exact fullImageConsOriginal_cpu_step
    ((fullCompile_gcCdr_originalWindow compiled runtime).subwindow
      (skip := 2) (kept := 3) (by decide)) cs entry (by decide) (by decide)
      (by intro suffix; cases suffix <;> rfl)
end SlispCompiler.Correctness
