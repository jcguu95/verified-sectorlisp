import SlispCompiler.Correctness.FullImageEvalCellRuntime415
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_eval_cell_header_window_readonly {image : Image}
    {before after : SectorLisp.X86.State} {start count : Nat}
    (loaded : RuntimeOriginalWindowLoaded image before start count)
    (memory : after.memory=before.memory) : RuntimeOriginalWindowLoaded image after start count := by
  intro i inside;rw [memory];exact loaded i inside

theorem runtimeOriginalWindow_evalCellHeader_cpu {image : Image}
    {machine : SectorLisp.X86.State} (loaded : RuntimeOriginalWindowLoaded image machine 415 7)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (site : EvalCellSite)
    (header : site = .expression ∨ site = .operator ∨
      site = .quoteCompare ∨ site = .arguments)
    (entry : machine.ip = BitVec.ofNat 16 (evalCellSiteOffset site)) :
    SectorLisp.X86.RuntimeCore.Step machine
      (SectorLisp.X86.RuntimeCore.execute false (evalCellSiteInstruction site)
        (evalCellSiteLength site) machine) := by
  have siteWindow : RuntimeOriginalWindowLoaded image machine
      (evalCellSiteOffset site) (evalCellSiteLength site) := by
    rcases header with rfl | rfl | rfl | rfl
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 0) (kept := 1) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 1) (kept := 1) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 2) (kept := 3) (by omega)
    · simpa [evalCellSiteOffset,evalCellSiteLength] using
        loaded.subwindow (skip := 5) (kept := 2) (by omega)
  have consumed := fetch_runtimeOriginalWindow_prefix siteWindow cs entry
    (by cases site <;> simp [evalCellSiteLength])
    (by cases site <;> rw [SectorLisp.X86.Binary.size] <;> decide)
  have decoded := eval_cell_site_certificate site
    ((SectorLisp.X86.fetch machine).drop (evalCellSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  refine ⟨false,?_⟩
  simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded]

theorem fullCompile_evalCellHeader_cpu_steps {text : String} {image : Image}
    {machine : SectorLisp.X86.State} (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.ip = BitVec.ofNat 16 415) :
    SectorLisp.X86.RuntimeCore.Steps 4 machine (evalCell4 machine) ∧
    (evalCell4 machine).ip = BitVec.ofNat 16 422 ∧
    RuntimeOriginalWindowLoaded image (evalCell4 machine) 415 7 := by
  have window := fullCompile_evalCellHeader_originalWindow compiled loaded
  have window1 : RuntimeOriginalWindowLoaded image (evalCell1 machine) 415 7 :=
    fullImage_eval_cell_header_window_readonly window (by rfl)
  have window2 : RuntimeOriginalWindowLoaded image (evalCell2 machine) 415 7 :=
    fullImage_eval_cell_header_window_readonly window (by rfl)
  have window3 : RuntimeOriginalWindowLoaded image (evalCell3 machine) 415 7 :=
    fullImage_eval_cell_header_window_readonly window (by rfl)
  have cs1 : (evalCell1 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have cs2 : (evalCell2 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have cs3 : (evalCell3 machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change machine.segments .cs = BitVec.ofNat 16 image.executionSegment
    exact cs
  have ip1 : (evalCell1 machine).ip = BitVec.ofNat 16 416 := by
    change machine.ip + 1 = 416
    rw [entry]
    rfl
  have ip2 : (evalCell2 machine).ip = BitVec.ofNat 16 417 := by
    change (evalCell1 machine).ip + 1 = 417
    rw [ip1]
    rfl
  have ip3 : (evalCell3 machine).ip = BitVec.ofNat 16 420 := by
    change (evalCell2 machine).ip + 3 = 420
    rw [ip2]
    rfl
  have first := runtimeOriginalWindow_evalCellHeader_cpu window cs
    .expression (Or.inl rfl) entry
  have second := runtimeOriginalWindow_evalCellHeader_cpu window1 cs1
    .operator (Or.inr (Or.inl rfl)) ip1
  have third := runtimeOriginalWindow_evalCellHeader_cpu window2 cs2
    .quoteCompare (Or.inr (Or.inr (Or.inl rfl))) ip2
  have fourth := runtimeOriginalWindow_evalCellHeader_cpu window3 cs3
    .arguments (Or.inr (Or.inr (Or.inr rfl))) ip3
  have steps : SectorLisp.X86.RuntimeCore.Steps 4 machine (evalCell4 machine) :=
    .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  have finalIp : (evalCell4 machine).ip = BitVec.ofNat 16 422 := by
    change (evalCell3 machine).ip + 2 = 422
    rw [ip3]
    rfl
  exact ⟨steps,finalIp,fullImage_eval_cell_header_window_readonly window (by rfl)⟩

end SlispCompiler.Correctness
