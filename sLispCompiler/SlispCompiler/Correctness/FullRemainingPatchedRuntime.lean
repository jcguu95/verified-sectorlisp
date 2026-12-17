import SlispCompiler.Correctness.FullPatchedRuntime
import SlispCompiler.Correctness.RemainingRuntimePatches

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Every entry of a successfully applied patch list had a successful label
    lookup.  This says only that a target was resolved, not what semantic body
    is located there. -/
theorem patchRuntime_lookup_of_mem {labels : List (Nat × Nat)}
    {patches : List (Nat × Nat × Nat)} {input output : Array Nat}
    {offset length label : Nat}
    (patched : Full.patchRuntime labels patches input = .ok output)
    (member : (offset,length,label) ∈ patches) :
    ∃ target, lookupLabel labels label = .ok target := by
  induction patches generalizing input with
  | nil => simp at member
  | cons patch patches ih =>
    rcases patch with ⟨headOffset,headLength,headLabel⟩
    simp only [List.mem_cons] at member
    cases found : lookupLabel labels headLabel with
    | error failure =>
      rw [Full.patchRuntime,found] at patched
      contradiction
    | ok headTarget =>
      rw [Full.patchRuntime,found] at patched
      rcases member with head | tail
      · cases head
        exact ⟨headTarget,found⟩
      · exact ih patched tail

theorem buildRuntime_lookup_of_patch_mem {labels : List (Nat × Nat)}
    {runtime : Array Nat} {offset length label : Nat}
    (built : Full.buildRuntime labels = .ok runtime)
    (member : (offset,length,label) ∈
      [(409,6,4),(240,6,6),(304,4,7),(288,3,8),
        (86,4,9),(170,4,10),(189,3,12)]) :
    ∃ target, lookupLabel labels label = .ok target := by
  unfold Full.buildRuntime at built
  exact patchRuntime_lookup_of_mem built member

theorem runtimeCode_selectedPatch_member {image : Image}
    {offset length label target index : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (found : lookupLabel image.labels label = .ok target)
    (indexBound : index < 3) (runtimeBound : offset+index < 471)
    (pointwise : ∀ {runtime : Array Nat} {index : Nat},
      Full.buildRuntime image.labels = .ok runtime → index < 3 →
      runtime[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]?) :
    (offset+index,BitVec.ofNat 8
      ((resolvedRuntimePatchBytes offset length target)[index]?.getD 0)) ∈
      image.runtimeCode := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := shape
  rw [runtimeEq]
  have patch := pointwise built indexBound
  have listBound : offset+index < runtime.toList.length := by
    simpa [size] using runtimeBound
  have selected := List.getElem?_eq_getElem listBound
  have zipped : (runtime.toList[offset+index],offset+index) ∈
      runtime.toList.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 selected
  apply List.mem_map.2
  refine ⟨(runtime.toList[offset+index],offset+index),zipped,?_⟩
  apply Prod.ext
  · rfl
  · change BitVec.ofNat 8 runtime.toList[offset+index] =
      BitVec.ofNat 8
        ((resolvedRuntimePatchBytes offset length target)[index]?.getD 0)
    have patchList : runtime.toList[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]? := by
      simpa using patch
    rw [selected] at patchList
    rw [← patchList]
    rfl

/-- Generic loaded-code decoder for any resolved runtime patch. -/
theorem patchedRuntime_selectedPatch_decode {image : Image} {machine : State}
    {offset length label target : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (unique : OffsetUnique image.runtimeCode)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 offset)
    (found : lookupLabel image.labels label = .ok target)
    (lengthBound : 3 ≤ length) (runtimeBound : offset+3 ≤ 471)
    (pointwise : ∀ {runtime : Array Nat} {index : Nat},
      Full.buildRuntime image.labels = .ok runtime → index < 3 →
      runtime[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]?) :
    ArchitectureCore.decode (fetch machine) =
      some (.base (.jumpRelative
        (BitVec.ofNat 16 (target+65536-(offset+3)))),3) := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := shape
  have oldShape : CompileImageRuntimeShape image :=
    ⟨runtime,size,runtimeEq⟩
  obtain ⟨byte,view⟩ := patchedRuntimeCodeLoaded_of_shape oldShape loaded
  apply patchedRuntime_decode_window_of_view view cs offset 3 ip
    (by decide) runtimeBound
  intro suffix
  have prefixEq :
      (List.range 3).map (fun i => (byte (offset+i)).toNat) =
      (List.range 3).map (fun i =>
        ((resolvedRuntimePatchBytes offset length target)[i]?).getD 0) := by
    apply List.map_congr_left
    intro i member
    have iBound := List.mem_range.mp member
    have same := unique.byte_eq
      (view.1 (offset+i) (by omega))
      (runtimeCode_selectedPatch_member
        (shape := ⟨runtime,built,size,runtimeEq⟩) found (by omega) (by omega)
        pointwise)
    have patchRange :
        ((resolvedRuntimePatchBytes offset length target)[i]?).getD 0 < 256 := by
      have alternatives : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases alternatives with h | h | h <;> subst i <;>
        simp [resolvedRuntimePatchBytes,relativeBytes,wordBytes] <;> omega
    have natSame := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at natSame
    rw [Nat.mod_eq_of_lt patchRange] at natSame
    exact natSame
  rw [prefixEq]
  have decoded := resolvedRuntimePatch_prefix_decode offset target suffix
  have rangeThree : List.range 3 = [0,1,2] := by decide
  rw [rangeThree]
  simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes,lengthBound,
    List.getElem?_cons_zero,List.getElem?_cons_succ] using decoded

theorem patchedRuntime_selectedPatch_step {image : Image} {machine : State}
    {offset length label target : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (unique : OffsetUnique image.runtimeCode)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 offset)
    (found : lookupLabel image.labels label = .ok target)
    (lengthBound : 3 ≤ length) (runtimeBound : offset+3 ≤ 471)
    (pointwise : ∀ {runtime : Array Nat} {index : Nat},
      Full.buildRuntime image.labels = .ok runtime → index < 3 →
      runtime[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]?) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (.jumpRelative (BitVec.ofNat 16 (target+65536-(offset+3)))) 3 machine) := by
  exact ⟨.base (.jumpRelative
      (BitVec.ofNat 16 (target+65536-(offset+3)))),3,
    patchedRuntime_selectedPatch_decode shape unique loaded cs ip found
      lengthBound runtimeBound pointwise,
    .base false (.jumpRelative
      (BitVec.ofNat 16 (target+65536-(offset+3)))) 3 machine⟩

def fullCompileRuntimePatchState (image : Image) (offset : Nat) : State :=
  setIp (loadBiosImage image) (BitVec.ofNat 16 offset)

def fullCompileRuntimePatchAfter (image : Image) (offset target : Nat) : State :=
  RuntimeCore.execute false
    (.jumpRelative (BitVec.ofNat 16 (target+65536-(offset+3)))) 3
    (fullCompileRuntimePatchState image offset)

private theorem fullCompile_selectedPatch_step {text : String} {image : Image}
    {offset length label target : Nat}
    (compiled : Full.compile text = .ok image)
    (found : lookupLabel image.labels label = .ok target)
    (lengthBound : 3 ≤ length) (runtimeBound : offset+3 ≤ 471)
    (pointwise : ∀ {runtime : Array Nat} {index : Nat},
      Full.buildRuntime image.labels = .ok runtime → index < 3 →
      runtime[offset+index]? =
        (resolvedRuntimePatchBytes offset length target)[index]?) :
    ArchitectureCore.Step (fullCompileRuntimePatchState image offset)
      (fullCompileRuntimePatchAfter image offset target) := by
  have loader := loaderCorrect text image compiled
  apply patchedRuntime_selectedPatch_step
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (found := found) (lengthBound := lengthBound)
    (runtimeBound := runtimeBound) (pointwise := pointwise)
  · simpa [fullCompileRuntimePatchState,RuntimePatchesLoaded,setIp] using
      loader.2.2.2.2.2.2.2.1
  · simpa [fullCompileRuntimePatchState,setIp] using loader.2.1
  · rfl

theorem fullCompile_consPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Step (fullCompileRuntimePatchState image 240)
        (fullCompileRuntimePatchAfter image 240 target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 240) (length := 6) (label := 6) built (by simp)
  refine ⟨target,found,?_⟩
  apply fullCompile_selectedPatch_step
    (offset := 240) (length := 6) (label := 6)
    compiled found (by decide) (by decide)
  intro runtime index built indexBound
  exact buildRuntime_consPatch_getElem? found built (by omega)

theorem fullCompile_gcPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 7 = .ok target ∧
      ArchitectureCore.Step (fullCompileRuntimePatchState image 304)
        (fullCompileRuntimePatchAfter image 304 target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 304) (length := 4) (label := 7) built (by simp)
  refine ⟨target,found,?_⟩
  apply fullCompile_selectedPatch_step
    (offset := 304) (length := 4) (label := 7)
    compiled found (by decide) (by decide)
  intro runtime index built indexBound
  exact buildRuntime_gcPatch_getElem? found built (by omega)

theorem fullCompile_readPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 8 = .ok target ∧
      ArchitectureCore.Step (fullCompileRuntimePatchState image 288)
        (fullCompileRuntimePatchAfter image 288 target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 288) (length := 3) (label := 8) built (by simp)
  refine ⟨target,found,?_⟩
  apply fullCompile_selectedPatch_step
    (offset := 288) (length := 3) (label := 8)
    compiled found (by decide) (by decide)
  intro runtime index built indexBound
  exact buildRuntime_readPatch_getElem? found built (by omega)

theorem fullCompile_getTokenPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      ArchitectureCore.Step (fullCompileRuntimePatchState image 86)
        (fullCompileRuntimePatchAfter image 86 target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 86) (length := 4) (label := 9) built (by simp)
  refine ⟨target,found,?_⟩
  apply fullCompile_selectedPatch_step
    (offset := 86) (length := 4) (label := 9)
    compiled found (by decide) (by decide)
  intro runtime index built indexBound
  exact buildRuntime_getTokenPatch_getElem? found built (by omega)

theorem fullCompile_printPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 10 = .ok target ∧
      ArchitectureCore.Step (fullCompileRuntimePatchState image 170)
        (fullCompileRuntimePatchAfter image 170 target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 170) (length := 4) (label := 10) built (by simp)
  refine ⟨target,found,?_⟩
  apply fullCompile_selectedPatch_step
    (offset := 170) (length := 4) (label := 10)
    compiled found (by decide) (by decide)
  intro runtime index built indexBound
  exact buildRuntime_printPatch_getElem? found built (by omega)

theorem fullCompile_internPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 12 = .ok target ∧
      ArchitectureCore.Step (fullCompileRuntimePatchState image 189)
        (fullCompileRuntimePatchAfter image 189 target) := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 189) (length := 3) (label := 12) built (by simp)
  refine ⟨target,found,?_⟩
  apply fullCompile_selectedPatch_step
    (offset := 189) (length := 3) (label := 12)
    compiled found (by decide) (by decide)
  intro runtime index built indexBound
  exact buildRuntime_internPatch_getElem? found built (by omega)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.patchRuntime_lookup_of_mem
#print axioms SlispCompiler.Correctness.runtimeCode_selectedPatch_member
#print axioms SlispCompiler.Correctness.patchedRuntime_selectedPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_consPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_gcPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_readPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_getTokenPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_printPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_internPatch_step
