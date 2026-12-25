import SlispCompiler.Correctness.FullImageNativeConditionalGateEvents
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageNativeGateBytes (kind : FullImageNativeBranchKind) (site target : Nat) : List Nat :=
  [kind.opcode.toNat,3,0xe9,3,0,0xe9]++relativeBytes target (site+8)

def FullImageNativeGateBytesLoaded (image : Image) (machine : ArchitecturalState)
    (kind : FullImageNativeBranchKind) (site target : Nat) : Prop :=
  ∀ i byte,((fullImageNativeGateBytes kind site target).map (BitVec.ofNat 8))[i]?=some byte →
    machine.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (site+i)))=byte

theorem fullImage_native_gate_loaded {image : Image} {machine : ArchitecturalState}
    {kind : FullImageNativeBranchKind} {site target : Nat}
    (loaded : FullImageNativeGateBytesLoaded image machine kind site target)
    (cs : machine.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeConditionalGateLoaded image machine kind site target := by
  constructor
  · constructor
    · rw [cs];exact loaded 0 kind.opcode (by cases kind <;> rfl)
    · rw [cs];exact loaded 1 3 (by cases kind <;> rfl)
  · rw [cs];exact loaded 2 0xe9 (by cases kind <;> rfl)
  · intro i byte selected
    have bound : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
    have shape : (([0xe9]++relativeBytes target ((site+5)+3)).map (BitVec.ofNat 8))[i]?=
        ((fullImageNativeGateBytes kind site target).map (BitVec.ofNat 8))[5+i]? := by
      have cases : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases cases with rfl|rfl|rfl <;> simp [fullImageNativeGateBytes,relativeBytes,wordBytes,Nat.add_assoc]
    have actual := loaded (5+i) byte (shape.symm.trans selected)
    simpa only [show site+(5+i)=site+5+i by omega] using actual
  · intro i byte selected
    have bound : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
    have relative : relativeBytes (site+8) ((site+2)+3)=[3,0] := by
      have arithmetic : site+8+65536-((site+2)+3)=65539 := by omega
      simp only [relativeBytes,arithmetic,wordBytes]
    have shape : (([0xe9]++relativeBytes (site+8) ((site+2)+3)).map (BitVec.ofNat 8))[i]?=
        ((fullImageNativeGateBytes kind site target).map (BitVec.ofNat 8))[2+i]? := by
      have cases : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases cases with rfl|rfl|rfl <;> simp [relative,fullImageNativeGateBytes]
    have actual := loaded (2+i) byte (shape.symm.trans selected)
    simpa only [show site+(2+i)=site+2+i by omega] using actual

theorem NativeLabel5RouteLoaded.equal_gate {image : Image} {machine : ArchitecturalState} {site equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine site equalTarget notSignTarget) :
    FullImageNativeGateBytesLoaded image machine .equal (site+2) equalTarget := by
  intro i byte selected
  have bound : i<8 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [fullImageNativeGateBytes,relativeBytes,wordBytes] using this
  have shape : ((fullImageNativeGateBytes .equal (site+2) equalTarget).map (BitVec.ofNat 8))[i]?=
      ((nativeLabel5EqualRouteBytes site equalTarget).map (BitVec.ofNat 8))[2+i]? := by
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [fullImageNativeGateBytes,FullImageNativeBranchKind.opcode,nativeLabel5EqualRouteBytes,relativeBytes,wordBytes,Nat.add_assoc]
  have actual := loaded.equal (2+i) byte (shape.symm.trans selected)
  simpa only [show site+(2+i)=site+2+i by omega] using actual

theorem NativeLabel5RouteLoaded.notSign_gate {image : Image} {machine : ArchitecturalState} {site equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine site equalTarget notSignTarget) :
    FullImageNativeGateBytesLoaded image machine .notSign (site+10) notSignTarget := by
  intro i byte selected
  have bound : i<8 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [fullImageNativeGateBytes,relativeBytes,wordBytes] using this
  have shape : ((fullImageNativeGateBytes .notSign (site+10) notSignTarget).map (BitVec.ofNat 8))[i]?=
      ((nativeLabel5NotSignRouteBytes site notSignTarget).map (BitVec.ofNat 8))[i]? := by
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [fullImageNativeGateBytes,FullImageNativeBranchKind.opcode,nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes,Nat.add_assoc]
  exact loaded.notSign i byte (shape.symm.trans selected)

theorem NativeLabel5RouteLoaded.runtime_jump {image : Image} {machine : ArchitecturalState} {site equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine site equalTarget notSignTarget) :
    NativeGcRelativeJumpLoaded image machine (site+18) 415 := by
  intro i byte selected
  have bound : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have shape : (([0xe9]++relativeBytes 415 ((site+18)+3)).map (BitVec.ofNat 8))[i]?=
      ((nativeLabel5NotSignRouteBytes site notSignTarget).map (BitVec.ofNat 8))[8+i]? := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [nativeLabel5NotSignRouteBytes,relativeBytes,wordBytes,Nat.add_assoc]
  have actual := loaded.notSign (8+i) byte (shape.symm.trans selected)
  simpa only [show site+10+(8+i)=site+18+i by omega] using actual

end SlispCompiler.Correctness
