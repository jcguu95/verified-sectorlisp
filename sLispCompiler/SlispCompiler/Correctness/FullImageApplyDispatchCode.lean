import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.ApplyDispatch

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_applyDispatch_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 334 ≤ index) (upper : index < 338) :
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

/-- Compiler patch provenance preserves raw334 through337. -/
theorem fullCompile_applyDispatch_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 334 ≤ offset) (upper : offset+length ≤ 338) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_applyDispatch_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


/-- Full compiler runtime provenance, with arbitrary AF only for TEST. -/
theorem fullCompile_apply_dispatch_site_core {text : String} {image : Image} {st : State}
    (site : ApplyDispatchSite) (auxiliary : Bool)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (applyDispatchSiteOffset site)) :
    ArchitectureCore.Step st (RuntimeCore.execute auxiliary (applyDispatchSiteInstruction site) 2 st) := by
  have window := fullCompile_applyDispatch_originalWindow compiled runtime
    (offset := applyDispatchSiteOffset site) (length := 2) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by decide) (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := apply_dispatch_site_certificate site ((fetch st).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  apply ArchitectureCore.base_step_lift
  exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

end SlispCompiler.Correctness
