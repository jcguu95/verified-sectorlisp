import SlispCompiler.Correctness.FullImageInternSkipBytes
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Both E9 certificates come from the actual assembled candidate window.
Aided by Muse Spark and Codex. -/
def NativeInternScanBranchLiteral (image : Image) (st : State) (target next : Nat) : Prop :=
  NativeSourceLiteralLoaded image st (target+29) ([0xae,0x75,3,0xe9,3,0,0xe9]++relativeBytes next (target+38))
theorem nativeInternScan_skip_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternScanBranchLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+32) (target+38) := by
  have short : relativeBytes (target+38) (target+32+3)=[3,0] := by
    unfold relativeBytes
    rw [show target+38+65536-(target+32+3)=65539 by omega]
    rfl
  intro i byte selected
  rw [short] at selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have picked : (([0xae,0x75,3,0xe9,3,0,0xe9]++relativeBytes next (target+38)).map (BitVec.ofNat 8))[3+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa using selected
  have actual := loaded (3+i) byte picked
  simpa [show target+29+(3+i)=target+32+i by omega] using actual

theorem nativeInternScan_match_loaded {image : Image} {st : State} {target next : Nat}
    (loaded : NativeInternScanBranchLiteral image st target next) :
    NativeGcRelativeJumpLoaded image st (target+35) next := by
  intro i byte selected
  have inside : i<3 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [relativeBytes,wordBytes] using this
  have picked : (([0xae,0x75,3,0xe9,3,0,0xe9]++relativeBytes next (target+38)).map (BitVec.ofNat 8))[6+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [relativeBytes,wordBytes,Nat.add_assoc] using selected
  have actual := loaded (6+i) byte picked
  simpa [show target+29+(6+i)=target+35+i by omega] using actual

theorem fullCompile_intern_scan_jumps_loaded {text : String} {image : Image} {st : State} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image st)
    (found : lookupLabel image.labels 30=.ok target) :
    ∃ next,lookupLabel image.labels 31=.ok next ∧ target+38≤65536 ∧
      NativeGcRelativeJumpLoaded image st (target+32) (target+38) ∧ NativeGcRelativeJumpLoaded image st (target+35) next := by
  obtain ⟨actual,actualFound,nextFound,base,_,window,_⟩ := fullCompile_nativeInternSkipCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  let next := target+29
  have relative : target+29-image.layout.codeStart=target-image.layout.codeStart+29 := by omega
  have literal : NativeInternScanBranchLiteral image st target next :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [next,relative,relativeBytes,wordBytes] using window) code
  have length := congrArg List.length window
  simp [relativeBytes,wordBytes] at length
  have bound : target+38≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨next,nextFound,bound,nativeInternScan_skip_loaded literal,nativeInternScan_match_loaded literal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeInternScan_skip_loaded
#print axioms SlispCompiler.Correctness.nativeInternScan_match_loaded
#print axioms SlispCompiler.Correctness.fullCompile_intern_scan_jumps_loaded
