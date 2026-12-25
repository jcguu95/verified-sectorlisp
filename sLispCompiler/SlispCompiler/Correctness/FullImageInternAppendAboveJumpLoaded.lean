import SlispCompiler.Correctness.FullImageInternAppendBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The successful second-guard E9 comes from actual compiler bytes.
Aided by Muse Spark and Codex. -/
def NativeInternAppendAboveLiteral (image : Image) (st : State) (target next : Nat) : Prop :=
  NativeSourceLiteralLoaded image st (target+13)
    ([0x3d]++wordBytes image.layout.symbolLimit++[0x77,3,0xe9,3,0,0xe9]++relativeBytes next (target+24))
theorem nativeInternAppendAbove_skip_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternAppendAboveLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+18) (target+24) := by
  have short : relativeBytes (target+24) (target+18+3)=[3,0] := by
    unfold relativeBytes
    rw [show target+24+65536-(target+18+3)=65539 by omega]
    rfl
  intro i byte selected
  rw [short] at selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have picked : (([0x3d]++wordBytes image.layout.symbolLimit++[0x77,3,0xe9,3,0,0xe9]++relativeBytes next (target+24)).map (BitVec.ofNat 8))[5+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [wordBytes] using selected
  have actual := loaded (5+i) byte picked
  simpa [show target+13+(5+i)=target+18+i by omega] using actual
theorem fullCompile_intern_append_above_jump_loaded {text : String} {image : Image} {st : State} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 32=.ok target) :
    target+24≤65536 ∧ NativeGcRelativeJumpLoaded image st (target+18) (target+24) := by
  obtain ⟨actual,next,returned,actualFound,_,_,_,base,_,_,_,window,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+13-image.layout.codeStart=target-image.layout.codeStart+13 := by omega
  have literal : NativeInternAppendAboveLiteral image st target next :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using window) code
  have length := congrArg List.length window
  simp [relativeBytes,wordBytes] at length
  have bound : target+24≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨bound,nativeInternAppendAbove_skip_loaded literal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeInternAppendAbove_skip_loaded
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_above_jump_loaded
