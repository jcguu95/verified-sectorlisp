import SlispCompiler.Correctness.FullImageMoveAlBiosEvents
import SlispCompiler.Correctness.FullImageNativeTestDiFrames
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.BuiltinHeader
import SlispCompiler.Correctness.FullImageConsCpuCertificates

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_atomTail_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : (285 ≤ index ∧ index < 288) ∨ (367 ≤ index ∧ index < 374))  :
    runtime[index]?=some (binaryByte index) := by
  have framed : runtime[index]?=(Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h | h | h | h | h | h | h <;> simp_all <;> rcases lower with h | h <;> omega
  rw [framed]
  simp only [List.getElem?_toArray,List.getElem?_take,
    show index<471 by rcases lower with h | h <;> omega,↓reduceIte]
  have binaryBound : index<Binary.bytes.length := by rw [Binary.size]; rcases lower with h | h <;> omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

/-- The actual compiler patch list excludes both ATOM tail windows. -/
theorem fullCompile_atomTail_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (window : (285 ≤ offset ∧ offset+length ≤ 288) ∨ (367 ≤ offset ∧ offset+length ≤ 374)) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_atomTail_value built
    (index := offset+i) (by rcases window with h | h <;> omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


theorem fullCompile_atom_tail_bytes {text : String} {image : Image} {machine : SectorLisp.Intel8086.Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeTestDiBytes machine 367 ∧
    FullImageShortBranchBytes 170 .notSign machine 369 ∧
    FullImageMoveAlBytes 4 machine 285 ∧
    machine.arch.memory (physical (machine.arch.segments .cs) 287)=0xc3 ∧
    machine.arch.memory (physical (machine.arch.segments .cs) 371)=0x31 ∧
    machine.arch.memory (physical (machine.arch.segments .cs) 372)=0xc0 ∧
    machine.arch.memory (physical (machine.arch.segments .cs) 373)=0xc3 := by
  have truth := fullCompile_atomTail_originalWindow compiled runtime (offset:=285) (length:=3) (by decide)
  have tail := fullCompile_atomTail_originalWindow compiled runtime (offset:=367) (length:=7) (by decide)
  rw [FullImageNativeTestDiBytes,FullImageShortBranchBytes,FullImageMoveAlBytes,cs]
  exact ⟨⟨tail 0 (by decide),tail 1 (by decide)⟩,⟨tail 2 (by decide),tail 3 (by decide)⟩,
    ⟨truth 0 (by decide),truth 1 (by decide)⟩,truth 2 (by decide),tail 4 (by decide),tail 5 (by decide),tail 6 (by decide)⟩

end SlispCompiler.Correctness
