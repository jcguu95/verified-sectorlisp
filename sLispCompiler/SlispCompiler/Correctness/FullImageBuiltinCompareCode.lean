import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
import SlispCompiler.Correctness.FullImageCmpAlBiosEvents
import SlispCompiler.Correctness.FullImageGcCallRoot
import SlispCompiler.Correctness.FullImageGcMoveSteps
import SectorLisp.X86.BuiltinHeader

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
private theorem buildRuntime_builtinCompare_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels = .ok runtime)
    {index : Nat} (lower : 260 ≤ index) (upper : index < 276) :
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

/-- Compiler patch provenance preserves raw260 through275. -/
theorem fullCompile_builtinCompare_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (lower : 260 ≤ offset) (upper : offset+length ≤ 276) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_builtinCompare_value built
    (index := offset+i) (by omega) (by omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩


inductive FullImageBuiltinCompareSite where
  | print | read | car | cdr
  deriving DecidableEq
namespace FullImageBuiltinCompareSite
def site : FullImageBuiltinCompareSite → Nat | .print => 260 | .read => 264 | .car => 268 | .cdr => 272
def immediate : FullImageBuiltinCompareSite → SectorLisp.Intel8086.Byte | .print => 28 | .read => 23 | .car => 34 | .cdr => 42
def displacement : FullImageBuiltinCompareSite → SectorLisp.Intel8086.Byte | .print => 151 | .read => 168 | .car => 113 | .cdr => 108
def kind : FullImageBuiltinCompareSite → FullImageShortBranchKind | .cdr => .below | _ => .equal
def target : FullImageBuiltinCompareSite → SectorLisp.Intel8086.Word | .print => 159 | .read => 180 | .car => 385 | .cdr => 384
def cmpArch (row : FullImageBuiltinCompareSite) (st : State) : State :=
  RuntimeCore.execute false (fullImageCmpAlInstruction row.immediate) 2 st
def arch (row : FullImageBuiltinCompareSite) (st : State) : State :=
  RuntimeCore.execute false (row.kind.coreInstruction row.displacement) 2 (row.cmpArch st)
theorem bounds (row : FullImageBuiltinCompareSite) : row.site+4≤65536 := by cases row <;> decide
theorem even (row : FullImageBuiltinCompareSite) : row.site%2=0 ∧ (row.site+2)%2=0 := by cases row <;> decide
end FullImageBuiltinCompareSite

/-- Every real compiler patch excludes the four actual byte-CMP/branch pairs. -/
theorem fullCompile_builtin_compare_bytes (row : FullImageBuiltinCompareSite)
    {text : String} {image : Image} {machine : SectorLisp.Intel8086.Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageCmpAlBytes row.immediate machine row.site ∧
      FullImageShortBranchBytes row.displacement row.kind machine (row.site+2) := by
  have window := fullCompile_builtinCompare_originalWindow compiled runtime
    (offset:=row.site) (length:=4) (by cases row <;> decide) (by cases row <;> decide)
  rw [FullImageCmpAlBytes,FullImageShortBranchBytes,cs]
  cases row <;> exact ⟨⟨window 0 (by decide),window 1 (by decide)⟩,
    ⟨window 2 (by decide),window 3 (by decide)⟩⟩
end SlispCompiler.Correctness
