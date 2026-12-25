import SlispCompiler.Correctness.FullImageNativeNodeJumpLoaded

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem NativeDispatchRootBelowRightLoaded.left_jump {image : Image} {machine : SectorLisp.X86.State} {site left right : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine site left right) :
    NativeGcRelativeJumpLoaded image machine (site+16) left := by
  intro i byte selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have shape : (([0xe9]++relativeBytes left ((site+16)+3)).map (BitVec.ofNat 8))[i]?=
      some (nativeDispatchRootBelowRightByte site left right (5+i)) := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,relativeBytes,wordBytes]
  have same := Option.some.inj (shape.symm.trans selected)
  have actual := loaded (5+i) (by omega)
  rw [same] at actual
  simpa only [show site+11+(5+i)=site+16+i by omega] using actual

theorem NativeDispatchRootBelowRightLoaded.right_jump {image : Image} {machine : SectorLisp.X86.State} {site left right : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine site left right) :
    NativeGcRelativeJumpLoaded image machine (site+19) right := by
  intro i byte selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have shape : (([0xe9]++relativeBytes right ((site+19)+3)).map (BitVec.ofNat 8))[i]?=
      some (nativeDispatchRootBelowRightByte site left right (8+i)) := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,relativeBytes,wordBytes]
  have same := Option.some.inj (shape.symm.trans selected)
  have actual := loaded (8+i) (by omega)
  rw [same] at actual
  simpa only [show site+11+(8+i)=site+19+i by omega] using actual

theorem NativeDispatchRootBelowRightLoaded.skip_jump {image : Image} {machine : SectorLisp.X86.State} {site left right : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine site left right) :
    NativeGcRelativeJumpLoaded image machine (site+13) (site+19) := by
  intro i byte selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have relative : relativeBytes (site+19) ((site+13)+3)=[3,0] := by
    have arithmetic : site+19+65536-((site+13)+3)=65539 := by omega
    simp only [relativeBytes,arithmetic,wordBytes]
  have shape : (([0xe9]++relativeBytes (site+19) ((site+13)+3)).map (BitVec.ofNat 8))[i]?=
      some (nativeDispatchRootBelowRightByte site left right (2+i)) := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [relative,nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,relativeBytes,wordBytes]
  have same := Option.some.inj (shape.symm.trans selected)
  have actual := loaded (2+i) (by omega)
  rw [same] at actual
  simpa only [show site+11+(2+i)=site+13+i by omega] using actual

end SlispCompiler.Correctness
