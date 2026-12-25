import SlispCompiler.Correctness.FullImageReadNativeEntry
import SlispCompiler.Correctness.FullImageNativeJumpCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Selected runtime E9 bytes form the actual arbitrary-word jump window.
This uses mutable loaded RAM and exact compiler patch provenance.
Aided by Muse Spark and Codex. -/
theorem fullCompile_runtime_patch_relative_loaded
    {text : String} {image : Image} {machine : State} {site label target : Nat}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine)
    (bound : site+3≤471) (found : lookupLabel image.labels label=.ok target)
    (pointwise : ∀ {bytes : Array Nat} {index : Nat}, Full.buildRuntime image.labels=.ok bytes → index<3 →
      bytes[site+index]?=(resolvedRuntimePatchBytes site 3 target)[index]?) :
    NativeGcRelativeJumpLoaded image machine site target := by
  intro i byte selected
  have inside : i<3 := by
    have h := (List.getElem?_eq_some_iff.mp selected).1
    simpa [relativeBytes,wordBytes] using h
  have member := runtimeCode_selectedPatch_member (offset:=site) (length:=3) (label:=label)
    (fullCompile_runtimeBuiltShape compiled) found inside (by omega) pointwise
  have actual := runtime (site+i) (BitVec.ofNat 8 ((resolvedRuntimePatchBytes site 3 target)[i]?.getD 0)) member
  have equal : BitVec.ofNat 8 ((resolvedRuntimePatchBytes site 3 target)[i]?.getD 0)=byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using selected
  exact actual.trans equal

theorem fullCompile_read_continuation_patch_selection (opening : Bool)
    {text : String} {image : Image} {machine : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine) :
    ∃ target, lookupLabel image.labels (if opening then 8 else 12)=.ok target ∧
      NativeGcRelativeJumpLoaded image machine (if opening then 288 else 189) target ∧
      machine.memory (physical (BitVec.ofNat 16 image.executionSegment) (if opening then 288 else 189))=0xe9 := by
  obtain ⟨bytes,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  cases opening
  · obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset:=189) (length:=3) (label:=12) built (by simp)
    have loaded := fullCompile_runtime_patch_relative_loaded compiled runtime (by decide : 189+3≤471) found
      (by intro bytes index built inside;exact buildRuntime_internPatch_getElem? found built inside)
    exact ⟨target,found,loaded,loaded 0 0xe9 (by simp [relativeBytes,wordBytes])⟩
  · obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset:=288) (length:=3) (label:=8) built (by simp)
    have loaded := fullCompile_runtime_patch_relative_loaded compiled runtime (by decide : 288+3≤471) found
      (by intro bytes index built inside;exact buildRuntime_readPatch_getElem? found built inside)
    exact ⟨target,found,loaded,loaded 0 0xe9 (by simp [relativeBytes,wordBytes])⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_runtime_patch_relative_loaded
#print axioms SlispCompiler.Correctness.fullCompile_read_continuation_patch_selection
