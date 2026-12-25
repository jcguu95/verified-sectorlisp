import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.BuiltinHeader
import SlispCompiler.Correctness.FullImageConsCpuCertificates

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_builtinFirstBranch_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 256 ≤ index) (upper : index < 260) :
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

/-- Compiler patch provenance preserves raw256 through259. -/
theorem fullCompile_builtinFirstBranch_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 256 ≤ offset) (upper : offset+length ≤ 260) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_builtinFirstBranch_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


theorem fullCompile_builtin_first_branch_bytes {text : String} {image : Image} {machine : SectorLisp.Intel8086.Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    machine.arch.memory (physical (machine.arch.segments .cs) 256)=0x8b ∧
    machine.arch.memory (physical (machine.arch.segments .cs) 257)=0x3c ∧
    FullImageShortBranchBytes 107 .equal machine 258 := by
  have window := fullCompile_builtinFirstBranch_originalWindow compiled runtime (offset:=256) (length:=4) (by decide) (by decide)
  rw [FullImageShortBranchBytes,cs]
  exact ⟨window 0 (by decide),window 1 (by decide),window 2 (by decide),window 3 (by decide)⟩

theorem fullCompile_builtin_first_cpu {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=256) :
    RuntimeCore.Step st (RuntimeCore.execute false (builtinSiteInstruction .first) 2 st) := by
  exact fullImageConsOriginal_cpu_step
    (fullCompile_builtinFirstBranch_originalWindow compiled runtime (offset:=256) (length:=2) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
end SlispCompiler.Correctness
