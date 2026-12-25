import SlispCompiler.Correctness.FullImageEvalCellHeaderCpu
import SlispCompiler.Correctness.FullImageBackwardBranchFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem buildRuntime_evalCellBranches_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 415 ≤ index) (upper : index < 430) :
    runtime[index]? = (SectorLisp.X86.Binary.bytes.take 471).toArray[index]? := by
  unfold Full.buildRuntime at built
  apply patchRuntime_getElem?_frame built
  intro offset length label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h <;>
    simp_all <;> omega

theorem buildRuntime_evalCellBranches_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 415 ≤ index) (upper : index < 430) :
    runtime[index]? = some (SectorLisp.X86.binaryByte index) := by
  rw [buildRuntime_evalCellBranches_getElem? built lower upper]
  simp only [List.getElem?_toArray, List.getElem?_take]
  simp only [show index < 471 by omega, ↓reduceIte]
  have binaryBound : index < SectorLisp.X86.Binary.bytes.length := by
    rw [SectorLisp.X86.Binary.size]
    omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [SectorLisp.X86.binaryByte, selected]

/-- Successful compilation plus the actual patched-runtime loader invariant
    expose exactly the unpatched 415..429 header and branch bytes. -/
theorem fullCompile_evalCellBranches_originalWindow {text : String}
    {image : Image} {machine : SectorLisp.X86.State}
    (compiled : Full.compile text = .ok image)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimeOriginalWindowLoaded image machine 415 15 := by
  obtain ⟨runtime,built,size,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have indexBounds : 415 ≤ 415+i ∧ 415+i < 430 := by omega
  have selected := buildRuntime_evalCellBranches_value built
    indexBounds.1 indexBounds.2
  have listSelected : runtime.toList[415+i]? =
      some (SectorLisp.X86.binaryByte (415+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped : (SectorLisp.X86.binaryByte (415+i),415+i) ∈ runtime.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  have member :
      (415+i,BitVec.ofNat 8 (SectorLisp.X86.binaryByte (415+i))) ∈ image.runtimeCode := by
    rw [runtimeEq]
    apply List.mem_map.2
    exact ⟨(SectorLisp.X86.binaryByte (415+i),415+i),zipped,rfl⟩
  exact loaded (415+i) (BitVec.ofNat 8 (SectorLisp.X86.binaryByte (415+i))) member

theorem fullCompile_eval_cell_branch_bytes {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageBackwardBranchBytes .equal machine 422 ∧ FullImageNativeCmpAxBytes machine 424 18 ∧
    FullImageBackwardBranchBytes .equal machine 427 ∧
    machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 429)=0x52 := by
  have window := fullCompile_evalCellBranches_originalWindow compiled runtime
  rw [FullImageBackwardBranchBytes,FullImageNativeCmpAxBytes,FullImageBackwardBranchBytes,cs]
  exact ⟨⟨window 7 (by decide),window 8 (by decide)⟩,
    ⟨window 9 (by decide),window 10 (by decide),window 11 (by decide)⟩,
    ⟨window 12 (by decide),window 13 (by decide)⟩,window 14 (by decide)⟩

end SlispCompiler.Correctness
