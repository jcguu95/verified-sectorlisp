import SlispCompiler.Correctness.FullImagePrintCode
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
import SectorLisp.X86.PrintListSites
import SectorLisp.X86.PrintAtomSites

/- Actual unpatched printer instruction windows; native170..173 stays separate.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

private theorem buildRuntime_print_body_value {labels : List (Nat × Nat)}
    {runtime : Array Nat} (built : Full.buildRuntime labels=.ok runtime)
    {index : Nat} (region : (122≤index ∧ index<170) ∨ (174≤index ∧ index<180)) :
    runtime[index]?=some (binaryByte index) := by
  have framed : runtime[index]?=(Binary.bytes.take 471).toArray[index]? := by
    unfold Full.buildRuntime at built
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases region with ⟨lower,upper⟩ | ⟨lower,upper⟩
    all_goals rcases member with h | h | h | h | h | h | h <;> simp_all <;> omega
  rw [framed]
  have bound : index<471 := by rcases region with h | h <;> omega
  simp only [List.getElem?_toArray,List.getElem?_take,bound,↓reduceIte]
  have binaryBound : index<Binary.bytes.length := by rw [Binary.size];omega
  have selected := List.getElem?_eq_getElem binaryBound
  rw [selected]
  simp [binaryByte,selected]

theorem fullCompile_print_body_originalWindow {text : String} {image : Image}
    {st : State} {offset length : Nat} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (region : (122≤offset ∧ offset+length≤170) ∨ (174≤offset ∧ offset+length≤180)) :
    RuntimeOriginalWindowLoaded image st offset length := by
  obtain ⟨runtime,built,_,runtimeEq⟩ := fullCompile_runtimeBuiltShape compiled
  intro i inside
  have selected := buildRuntime_print_body_value built (index:=offset+i) (by rcases region with h | h <;> omega)
  have listSelected : runtime.toList[offset+i]?=some (binaryByte (offset+i)) := by
    simpa only [Array.getElem?_toList] using selected
  have zipped := List.mk_mem_zipIdx_iff_getElem?.2 listSelected
  apply loaded (offset+i) (BitVec.ofNat 8 (binaryByte (offset+i)))
  rw [runtimeEq]
  exact List.mem_map.2 ⟨_,zipped,rfl⟩

inductive PrintRuntimeCallSite where | head | tail | character deriving DecidableEq

def PrintRuntimeCallSite.offset : PrintRuntimeCallSite → Nat | .head => 128 | .tail => 142 | .character => 167

def PrintRuntimeCallSite.target : PrintRuntimeCallSite → Nat | .head => 167 | .tail => 167 | .character => 149

theorem print_runtime_call_bytes (site : PrintRuntimeCallSite) :
    (List.range 3).map (fun i => binaryByte (site.offset+i))=
      [0xe8]++relativeBytes site.target (site.offset+3) := by
  cases site <;> decide

theorem fullCompile_print_runtime_call_loaded (site : PrintRuntimeCallSite)
    {text : String} {image : Image} {st : State}
    (compiled : Full.compile text=.ok image) (loaded : RuntimePatchesLoaded image st) :
    NativeSourceLiteralLoaded image st site.offset ([0xe8]++relativeBytes site.target (site.offset+3)) := by
  have window := fullCompile_print_body_originalWindow (offset:=site.offset) (length:=3) compiled loaded
    (by cases site <;> exact Or.inl ⟨by decide,by decide⟩)
  intro i byte selected
  have picked : (((List.range 3).map (fun j => binaryByte (site.offset+j))).map (BitVec.ofNat 8))[i]?=some byte := by
    rw [print_runtime_call_bytes];exact selected
  have inside : i<3 := by
    have valid := List.getElem?_eq_some_iff.1 picked
    simpa using valid.1
  have value : byte=BitVec.ofNat 8 (binaryByte (site.offset+i)) := by
    simp only [List.getElem?_map] at picked
    rw [List.getElem?_eq_getElem (show i<(List.range 3).length by simpa using inside)] at picked
    simp only [List.getElem_range,Option.map_some,Option.some.injEq] at picked
    exact picked.symm
  rw [value]
  exact window i inside

end SlispCompiler.Correctness
