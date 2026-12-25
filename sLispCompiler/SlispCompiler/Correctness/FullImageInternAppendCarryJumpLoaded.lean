import SlispCompiler.Correctness.FullImageInternAppendBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Both E9 certificates come from the actual assembled candidate window.
Aided by Muse Spark and Codex. -/
def NativeInternAppendCarryLiteral (image : Image) (st : State) (target next : Nat) : Prop :=
  NativeSourceLiteralLoaded image st (target+3) ([0x01,0xc8,0x72,3,0xe9,3,0,0xe9]++relativeBytes next (target+13))
theorem nativeInternAppendCarry_skip_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternAppendCarryLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+7) (target+13) := by
  have short : relativeBytes (target+13) (target+7+3)=[3,0] := by
    unfold relativeBytes
    rw [show target+13+65536-(target+7+3)=65539 by omega]
    rfl
  intro i byte selected
  rw [short] at selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have picked : (([0x01,0xc8,0x72,3,0xe9,3,0,0xe9]++relativeBytes next (target+13)).map (BitVec.ofNat 8))[4+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa using selected
  have actual := loaded (4+i) byte picked
  simpa [show target+3+(4+i)=target+7+i by omega] using actual

theorem fullCompile_intern_append_carry_jump_loaded {text : String} {image : Image} {st : State} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 32=.ok target) :
    target+13≤65536 ∧ NativeGcRelativeJumpLoaded image st (target+7) (target+13) := by
  obtain ⟨actual,next,returned,actualFound,_,_,_,base,_,_,window,_,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+3-image.layout.codeStart=target-image.layout.codeStart+3 := by omega
  have literal : NativeInternAppendCarryLiteral image st target next :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative,relativeBytes,wordBytes] using window) code
  have length := congrArg List.length window
  simp [relativeBytes,wordBytes] at length
  have bound : target+13≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨bound,nativeInternAppendCarry_skip_loaded literal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeInternAppendCarry_skip_loaded
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_carry_jump_loaded
