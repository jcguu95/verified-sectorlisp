import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Both E9 certificates come from the actual assembled candidate window.
Aided by Muse Spark and Codex. -/
def NativeInternCandidateBranchLiteral (image : Image) (st : State) (target next : Nat) : Prop :=
  NativeSourceLiteralLoaded image st (target+6) ([0x38,0x3d,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+16))
theorem nativeInternCandidate_skip_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternCandidateBranchLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+10) (target+16) := by
  have short : relativeBytes (target+16) (target+10+3)=[3,0] := by
    unfold relativeBytes
    rw [show target+16+65536-(target+10+3)=65539 by omega]
    rfl
  intro i byte selected
  rw [short] at selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have picked : (([0x38,0x3d,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+16)).map (BitVec.ofNat 8))[4+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa using selected
  have actual := loaded (4+i) byte picked
  simpa [show target+6+(4+i)=target+10+i by omega] using actual

theorem nativeInternCandidate_append_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternCandidateBranchLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+13) next := by
  intro i byte selected
  have inside : i<3 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [relativeBytes,wordBytes] using this
  have picked : (([0x38,0x3d,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+16)).map (BitVec.ofNat 8))[7+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [relativeBytes,wordBytes,Nat.add_assoc] using selected
  have actual := loaded (7+i) byte picked
  simpa [show target+6+(7+i)=target+13+i by omega] using actual

theorem fullCompile_intern_candidate_jumps_loaded {text : String} {image : Image} {st : State} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 30=.ok target) :
    ∃ next,lookupLabel image.labels 32=.ok next ∧ target+16≤65536 ∧
      NativeGcRelativeJumpLoaded image st (target+10) (target+16) ∧ NativeGcRelativeJumpLoaded image st (target+13) next := by
  obtain ⟨actual,next,actualFound,nextFound,base,_,_,_,_,window⟩ := fullCompile_nativeInternCandidateCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+6-image.layout.codeStart=target-image.layout.codeStart+6 := by omega
  have literal : NativeInternCandidateBranchLiteral image st target next :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using window) code
  have length := congrArg List.length window
  simp [relativeBytes,wordBytes] at length
  have bound : target+16≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨next,nextFound,bound,nativeInternCandidate_skip_loaded literal,nativeInternCandidate_append_loaded literal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeInternCandidate_skip_loaded
#print axioms SlispCompiler.Correctness.nativeInternCandidate_append_loaded
#print axioms SlispCompiler.Correctness.fullCompile_intern_candidate_jumps_loaded
