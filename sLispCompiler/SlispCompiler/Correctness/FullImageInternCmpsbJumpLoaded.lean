import SlispCompiler.Correctness.FullImageInternCompareBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Both E9 certificates come from the actual assembled candidate window.
Aided by Muse Spark and Codex. -/
def NativeInternCmpsbBranchLiteral (image : Image) (st : State) (target next : Nat) : Prop :=
  NativeSourceLiteralLoaded image st (target+16) ([0xf3,0xa6,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+26))
theorem nativeInternCmpsb_skip_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternCmpsbBranchLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+20) (target+26) := by
  have short : relativeBytes (target+26) (target+20+3)=[3,0] := by
    unfold relativeBytes
    rw [show target+26+65536-(target+20+3)=65539 by omega]
    rfl
  intro i byte selected
  rw [short] at selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have picked : (([0xf3,0xa6,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+26)).map (BitVec.ofNat 8))[4+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa using selected
  have actual := loaded (4+i) byte picked
  simpa [show target+16+(4+i)=target+20+i by omega] using actual

theorem nativeInternCmpsb_match_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternCmpsbBranchLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+23) next := by
  intro i byte selected
  have inside : i<3 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [relativeBytes,wordBytes] using this
  have picked : (([0xf3,0xa6,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+26)).map (BitVec.ofNat 8))[7+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [relativeBytes,wordBytes,Nat.add_assoc] using selected
  have actual := loaded (7+i) byte picked
  simpa [show target+16+(7+i)=target+23+i by omega] using actual

theorem fullCompile_intern_cmpsb_jumps_loaded {text : String} {image : Image} {st : State} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 30=.ok target) :
    ∃ next,lookupLabel image.labels 33=.ok next ∧ target+26≤65536 ∧
      NativeGcRelativeJumpLoaded image st (target+20) (target+26) ∧ NativeGcRelativeJumpLoaded image st (target+23) next := by
  obtain ⟨actual,next,actualFound,nextFound,base,window⟩ := fullCompile_nativeInternCompareCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+16-image.layout.codeStart=target-image.layout.codeStart+16 := by omega
  have literal : NativeInternCmpsbBranchLiteral image st target next :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using window) code
  have length := congrArg List.length window
  simp [relativeBytes,wordBytes] at length
  have bound : target+26≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨next,nextFound,bound,nativeInternCmpsb_skip_loaded literal,nativeInternCmpsb_match_loaded literal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeInternCmpsb_skip_loaded
#print axioms SlispCompiler.Correctness.nativeInternCmpsb_match_loaded
#print axioms SlispCompiler.Correctness.fullCompile_intern_cmpsb_jumps_loaded
