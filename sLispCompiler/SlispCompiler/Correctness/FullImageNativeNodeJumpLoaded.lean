import SlispCompiler.Correctness.FullImageNativeBranchLoaded
import SlispCompiler.Correctness.FullImageGcRouteJumpCode

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_node_skip_relative (site : Nat) : relativeBytes (site+11) (site+8)=[3,0] := by
  have arithmetic : site+11+65536-(site+8)=65539 := by omega
  simp only [relativeBytes,arithmetic,wordBytes]

theorem NativeDispatchNodePrefixLoaded.equal_jump {image : Image} {machine : SectorLisp.X86.State} {node site body : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine node site body) :
    NativeGcRelativeJumpLoaded image machine (site+8) body := by
  intro i byte selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have slice : (((nativeDispatchNodePrefixBytes node site body).map (BitVec.ofNat 8)).drop 8).take 3=
      ([0xe9]++relativeBytes body ((site+8)+3)).map (BitVec.ofNat 8) := by
    simp [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,wordBytes,relativeBytes]
  have member := congrArg (fun xs : List Byte => xs[i]?) slice
  simp only [List.getElem?_take,inside,ite_true,List.getElem?_drop,selected] at member
  simpa only [Nat.add_assoc] using loaded (8+i) byte member

theorem NativeDispatchNodePrefixLoaded.equal_skip {image : Image} {machine : SectorLisp.X86.State} {node site body : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine node site body) :
    NativeGcRelativeJumpLoaded image machine (site+5) (site+11) := by
  intro i byte selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have slice : (((nativeDispatchNodePrefixBytes node site body).map (BitVec.ofNat 8)).drop 5).take 3=
      ([0xe9]++relativeBytes (site+11) ((site+5)+3)).map (BitVec.ofNat 8) := by
    rw [fullImage_native_node_skip_relative]
    simp [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,wordBytes,relativeBytes]
  have member := congrArg (fun xs : List Byte => xs[i]?) slice
  simp only [List.getElem?_take,inside,ite_true,List.getElem?_drop,selected] at member
  simpa only [Nat.add_assoc] using loaded (5+i) byte member

end SlispCompiler.Correctness
