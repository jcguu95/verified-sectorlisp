import SlispCompiler.Correctness.FullCompileLoaderCertificate
import SlispCompiler.Correctness.NativeLabelProvenance

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def evalPatchBytes (target : Nat) : List Nat :=
  [0xe9] ++ relativeBytes target 412 ++ List.replicate 3 0x90

/-- The compiler image contains the exact post-patch Eval entry bytes. -/
theorem runtimeCode_evalPatch_member {image : Image} {target index : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (label4 : lookupLabel image.labels 4 = .ok target)
    (indexBound : index < 6) :
    (409+index,BitVec.ofNat 8 ((evalPatchBytes target)[index]?.getD 0)) ∈
      image.runtimeCode := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := shape
  rw [runtimeEq]
  have patch := buildRuntime_evalPatch_getElem? label4 built indexBound
  have listBound : 409+index < runtime.toList.length := by
    simpa [size] using (show 409+index < 471 by omega)
  have selected := List.getElem?_eq_getElem listBound
  have zipped : (runtime.toList[409+index],409+index) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 selected
  apply List.mem_map.2
  refine ⟨(runtime.toList[409+index],409+index),zipped,?_⟩
  apply Prod.ext
  · rfl
  · change BitVec.ofNat 8 runtime.toList[409+index] =
      BitVec.ofNat 8 ((evalPatchBytes target)[index]?.getD 0)
    have patchList : runtime.toList[409+index]? =
        (evalPatchBytes target)[index]? := by
      simpa [evalPatchBytes] using patch
    rw [selected] at patchList
    rw [← patchList]
    rfl

theorem evalPatch_decode (target : Nat) (suffix : List Nat) :
    ArchitectureCore.decode (evalPatchBytes target ++ suffix) =
      some (.base (.jumpRelative
        (BitVec.ofNat 16 (target+65536-412))),3) := by
  let displacement := (target+65536-412) % 65536
  have assembled : BitVec.ofNat 16
      (displacement % 256 + 256 * (displacement / 256 % 256)) =
      BitVec.ofNat 16 (target+65536-412) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (0xe9::displacement%256::displacement/256%256::
        List.replicate 3 0x90 ++ suffix) = none := by rfl
  unfold evalPatchBytes relativeBytes
  change ArchitectureCore.decode
      (0xe9::displacement%256::displacement/256%256::
        List.replicate 3 0x90 ++ suffix) = _
  have nops : List.replicate 3 0x90 = [0x90,0x90,0x90] := by decide
  rw [nops] at logicNone ⊢
  have logicNone' : LogicCore.decode
      (0xe9::displacement%256::displacement/256%256::
        0x90::0x90::0x90::suffix) = none := by
    simpa using logicNone
  simp [ArchitectureCore.decode,RuntimeCore.decode,logicNone',assembled]

theorem evalPatch_prefix_decode (target : Nat) (suffix : List Nat) :
    ArchitectureCore.decode
      ((List.range 3).map (fun i =>
        ((evalPatchBytes target)[i]?).getD 0) ++ suffix) =
      some (.base (.jumpRelative
        (BitVec.ofNat 16 (target+65536-412))),3) := by
  have rangeThree : List.range 3 = [0,1,2] := by decide
  rw [rangeThree]
  let displacement := (target+65536-412) % 65536
  have assembled : BitVec.ofNat 16
      (displacement % 256 + 256 * (displacement / 256 % 256)) =
      BitVec.ofNat 16 (target+65536-412) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  have logicNone : LogicCore.decode
      (0xe9::displacement%256::displacement/256%256::suffix) = none := by rfl
  change ArchitectureCore.decode
      (0xe9::displacement%256::displacement/256%256::suffix) = _
  simp [ArchitectureCore.decode,RuntimeCore.decode,logicNone,assembled]

private theorem take_range_six (count : Nat) (bound : count ≤ 6) :
    (List.range 6).take count = List.range count := by
  have alternatives : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨
      count = 4 ∨ count = 5 ∨ count = 6 := by omega
  rcases alternatives with h | h | h | h | h | h | h <;> subst count <;> rfl

/-- Fetch only the consumed bytes from an explicit post-patch runtime view.
    No byte is identified with the original `Binary.bytes`. -/
theorem fetch_patchedRuntime_prefix_of_view {image : Image} {machine : State}
    {byte : Nat → Byte}
    (view : PatchedRuntimeView image machine byte)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (offset count : Nat)
    (ip : machine.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (runtimeBound : offset+count ≤ 471) :
    (fetch machine).take count =
      (List.range count).map (fun i => (byte (offset+i)).toNat) := by
  unfold fetch
  rw [← List.map_take,take_range_six count countBound]
  apply List.map_congr_left
  intro i member
  have iBound := List.mem_range.mp member
  have address : machine.ip + BitVec.ofNat 16 i =
      BitVec.ofNat 16 (offset+i) := by
    rw [ip]
    exact BitVec.ofNat_add_ofNat offset i
  rw [cs,address]
  exact congrArg BitVec.toNat (view.2 (offset+i) (by omega))

/-- Decoder transport over arbitrary fetch suffixes for the actual patched
    runtime byte witness. -/
theorem patchedRuntime_decode_window_of_view {image : Image} {machine : State}
    {byte : Nat → Byte}
    (view : PatchedRuntimeView image machine byte)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (offset count : Nat)
    (ip : machine.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (runtimeBound : offset+count ≤ 471)
    {instruction : ArchitectureCore.Instruction} {length : Nat}
    (decoded : ∀ suffix : List Nat,
      ArchitectureCore.decode
        ((List.range count).map (fun i => (byte (offset+i)).toNat) ++ suffix) =
          some (instruction,length)) :
    ArchitectureCore.decode (fetch machine) = some (instruction,length) := by
  have consumed := fetch_patchedRuntime_prefix_of_view view cs offset count ip
    countBound runtimeBound
  have window := decoded ((fetch machine).drop count)
  rw [← consumed,List.take_append_drop] at window
  exact window

/-- The exact image patch, its loaded-memory invariant, and offset uniqueness
    determine the instruction fetched at the old Eval entry. -/
theorem patchedRuntime_evalPatch_decode {image : Image} {machine : State}
    {target : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (unique : OffsetUnique image.runtimeCode)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 409)
    (label4 : lookupLabel image.labels 4 = .ok target) :
    ArchitectureCore.decode (fetch machine) =
      some (.base (.jumpRelative
        (BitVec.ofNat 16 (target+65536-412))),3) := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := shape
  have oldShape : CompileImageRuntimeShape image :=
    ⟨runtime,size,runtimeEq⟩
  obtain ⟨byte,view⟩ := patchedRuntimeCodeLoaded_of_shape oldShape loaded
  apply patchedRuntime_decode_window_of_view view cs 409 3 ip
    (by decide) (by decide)
  intro suffix
  have prefixEq :
      (List.range 3).map (fun i => (byte (409+i)).toNat) =
      (List.range 3).map (fun i =>
        ((evalPatchBytes target)[i]?).getD 0) := by
    apply List.map_congr_left
    intro i member
    have iBound := List.mem_range.mp member
    have same := unique.byte_eq
      (view.1 (409+i) (by omega))
      (runtimeCode_evalPatch_member
        (shape := ⟨runtime,built,size,runtimeEq⟩) label4 (by omega))
    have patchRange : ((evalPatchBytes target)[i]?).getD 0 < 256 := by
      have alternatives : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases alternatives with h | h | h <;> subst i <;>
        simp [evalPatchBytes,relativeBytes,wordBytes] <;> omega
    have natSame := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at natSame
    rw [Nat.mod_eq_of_lt patchRange] at natSame
    exact natSame
  rw [prefixEq]
  exact evalPatch_prefix_decode target suffix

theorem patchedRuntime_evalPatch_step {image : Image} {machine : State}
    {target : Nat}
    (shape : CompileImageRuntimeBuiltShape image)
    (unique : OffsetUnique image.runtimeCode)
    (loaded : RuntimePatchesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 409)
    (label4 : lookupLabel image.labels 4 = .ok target) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false
        (.jumpRelative (BitVec.ofNat 16 (target+65536-412))) 3 machine) := by
  exact ⟨.base (.jumpRelative
      (BitVec.ofNat 16 (target+65536-412))),3,
    patchedRuntime_evalPatch_decode shape unique loaded cs ip label4,
    .base false (.jumpRelative
      (BitVec.ofNat 16 (target+65536-412))) 3 machine⟩

/-- The actual loaded full image, with control positioned at the historical
    runtime Eval entry.  Only IP changes; the certified loader memory remains
    exactly the one produced by `loadBiosImage`. -/
def fullCompileEvalPatchState (image : Image) : State :=
  setIp (loadBiosImage image) (BitVec.ofNat 16 409)

def fullCompileEvalPatchAfter (image : Image) : State :=
  RuntimeCore.execute false
    (.jumpRelative
      (BitVec.ofNat 16 ((image.entry+13)+65536-412))) 3
    (fullCompileEvalPatchState image)

/-- Every successful full compiler output executes its actual patched Eval
    entry as one architecture step into the native label-4 body. -/
theorem fullCompile_evalPatch_step {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ArchitectureCore.Step (fullCompileEvalPatchState image)
      (fullCompileEvalPatchAfter image) := by
  have loader := loaderCorrect text image compiled
  apply patchedRuntime_evalPatch_step
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (label4 := fullCompile_label4 compiled)
  · simpa [fullCompileEvalPatchState,RuntimePatchesLoaded,setIp] using
      loader.2.2.2.2.2.2.2.1
  · simpa [fullCompileEvalPatchState,setIp] using loader.2.1
  · rfl

theorem fullCompileEvalPatchAfter_ip (image : Image) :
    (fullCompileEvalPatchAfter image).ip =
      BitVec.ofNat 16 (image.entry+13) := by
  simp [fullCompileEvalPatchAfter,fullCompileEvalPatchState,
    RuntimeCore.execute,setIp,BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fetch_patchedRuntime_prefix_of_view
#print axioms SlispCompiler.Correctness.patchedRuntime_decode_window_of_view
#print axioms SlispCompiler.Correctness.runtimeCode_evalPatch_member
#print axioms SlispCompiler.Correctness.evalPatch_decode
#print axioms SlispCompiler.Correctness.evalPatch_prefix_decode
#print axioms SlispCompiler.Correctness.patchedRuntime_evalPatch_decode
#print axioms SlispCompiler.Correctness.patchedRuntime_evalPatch_step
#print axioms SlispCompiler.Correctness.fullCompile_evalPatch_step
#print axioms SlispCompiler.Correctness.fullCompileEvalPatchAfter_ip
