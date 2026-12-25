import SlispCompiler.Correctness.FullImageNativeNodeSourceRoutes
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual compiler's median/drop search on an arbitrary AX word. This
includes atoms and dynamic pointers and has no assumed successful CPU trace. -/
def fullImageNativeWordSearch : Nat → List Nat → Word → Option Nat
  | 0,_,_ => none
  | fuel+1,nodes,value =>
    match nodes.drop (nodes.length/2) with
    | [] => none
    | pivot::right =>
      if value=BitVec.ofNat 16 (32768+4*pivot) then some pivot
      else if value.toNat<(BitVec.ofNat 16 (32768+4*pivot)).toNat then
        fullImageNativeWordSearch fuel (nodes.take (nodes.length/2)) value
      else fullImageNativeWordSearch fuel right value

def FullImageNativeDispatchResult (image : Image) (selected : Option Nat) (machine : ArchitecturalState) : Prop :=
  match selected with
  | some node => ∃ target sourceCell,lookupLabel image.labels (1000+node)=.ok target ∧
      imageHeap image node=some sourceCell ∧ machine.ip=BitVec.ofNat 16 target
  | none => ∃ target,lookupLabel image.labels 5=.ok target ∧ machine.ip=BitVec.ofNat 16 target

@[simp] theorem fullImage_native_word_search_empty (fuel : Nat) (value : Word) :
    fullImageNativeWordSearch fuel [] value=none := by cases fuel <;> rfl

theorem fullImage_native_word_search_found {fuel node : Nat} {nodes : List Nat} {value : Word}
    (found : fullImageNativeWordSearch fuel nodes value=some node) :
    node∈nodes ∧ value=BitVec.ofNat 16 (32768+4*node) := by
  induction fuel generalizing nodes node with
  | zero => simp [fullImageNativeWordSearch] at found
  | succ fuel ih =>
    simp only [fullImageNativeWordSearch] at found
    split at found
    · contradiction
    next pivot right split =>
      split at found
      next equal =>
        have same := Option.some.inj found
        subst node
        exact ⟨List.mem_of_mem_drop (by rw [split];simp),equal⟩
      next unequal =>
        split at found
        next less =>
          obtain ⟨member,equal⟩ := ih found
          exact ⟨List.mem_of_mem_take member,equal⟩
        next greater =>
          obtain ⟨member,equal⟩ := ih found
          exact ⟨List.mem_of_mem_drop (by rw [split];simp [member]),equal⟩

theorem FullImageNativeDispatchResult.enclosing {image : Image} {selected : Option Nat} {machine : ArchitecturalState}
    (result : FullImageNativeDispatchResult image selected machine) : NativeDispatchEnclosingContinuation image machine := by
  cases selected with
  | none => exact Or.inr result
  | some node => obtain ⟨target,sourceCell,found,lookup,ip⟩ := result;exact Or.inl ⟨node,target,sourceCell,found,lookup,ip⟩

end SlispCompiler.Correctness
