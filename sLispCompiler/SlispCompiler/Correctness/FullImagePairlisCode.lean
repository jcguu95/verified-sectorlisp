import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.PairlisMachine

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_pairlis_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 344 ≤ index) (upper : index < 367) :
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

/-- Compiler patch provenance preserves raw344 through366. -/
theorem fullCompile_pairlis_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 344 ≤ offset) (upper : offset+length ≤ 367) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_pairlis_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


/-- Full compiler runtime provenance, for every original Pairlis site, with arbitrary TEST AF. -/
theorem fullCompile_pairlis_site_core {text : String} {image : Image} {st : State}
    (site : PairlisSite) (auxiliary : Bool)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip = BitVec.ofNat 16 (pairlisSiteOffset site)) :
    ArchitectureCore.Step st (RuntimeCore.execute auxiliary (pairlisSiteInstruction site) (pairlisSiteLength site) st) := by
  have window := fullCompile_pairlis_originalWindow compiled runtime
    (offset := pairlisSiteOffset site) (length := pairlisSiteLength site) (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry (by cases site <;> decide) (by cases site <;> rw [Binary.size] <;> decide)
  have decoded := pairlis_site_certificate site ((fetch st).drop (pairlisSiteLength site))
  rw [← consumed,List.take_append_drop] at decoded
  apply ArchitectureCore.base_step_lift
  exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,decoded]⟩

end SlispCompiler.Correctness
