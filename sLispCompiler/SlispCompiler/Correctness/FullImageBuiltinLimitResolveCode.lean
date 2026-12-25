import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.BuiltinHeader

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_builtinLimitResolve_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 251 ≤ index) (upper : index < 256) :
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

/-- Compiler patch provenance preserves raw251 through255. -/
theorem fullCompile_builtinLimitResolve_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 251 ≤ offset) (upper : offset+length ≤ 256) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_builtinLimitResolve_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


theorem fullCompile_builtin_limit_resolve_bytes {text : String} {image : Image} {machine : SectorLisp.Intel8086.Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeCmpAxBytes machine 251 50 ∧ FullImageShortBranchBytes 73 .above machine 254 := by
  have window := fullCompile_builtinLimitResolve_originalWindow compiled runtime (offset:=251) (length:=5) (by decide) (by decide)
  rw [FullImageNativeCmpAxBytes,FullImageShortBranchBytes,cs]
  exact ⟨⟨window 0 (by decide),window 1 (by decide),window 2 (by decide)⟩,
    ⟨window 3 (by decide),window 4 (by decide)⟩⟩
end SlispCompiler.Correctness
