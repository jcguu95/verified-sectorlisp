import SlispCompiler.Correctness.FullImageNativeSourceHeaderSourceGuard
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- The assembler's successful branch trampoline contains E9 03 00. -/
theorem nativeSourceHeader_skip_loaded {image : Image} {st : State} {site reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image st site reject) :
    NativeGcRelativeJumpLoaded image st (site+12) (site+18) := by
  have short : relativeBytes (site+18) (site+12+3)=[3,0] := by
    unfold relativeBytes
    rw [show site+18+65536-(site+12+3)=65539 by omega]
    rfl
  intro i byte selected
  rw [short] at selected
  have inside : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have picked : ((nativeSourceCellRejectBranchBytes site reject).map (BitVec.ofNat 8))[2+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [nativeSourceCellRejectBranchBytes] using selected
  have actual := loaded (2+i) byte picked
  simpa [show site+10+(2+i)=site+12+i by omega] using actual
/-- The rejected branch trampoline uses the assembler-relocated displacement. -/
theorem nativeSourceHeader_reject_loaded {image : Image} {st : State} {site reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image st site reject) :
    NativeGcRelativeJumpLoaded image st (site+15) reject := by
  intro i byte selected
  have inside : i<3 := by
    have := (List.getElem?_eq_some_iff.mp selected).1
    simpa [relativeBytes,wordBytes] using this
  have picked : ((nativeSourceCellRejectBranchBytes site reject).map (BitVec.ofNat 8))[5+i]?=some byte := by
    have choices : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases choices with rfl|rfl|rfl <;> simpa [nativeSourceCellRejectBranchBytes,relativeBytes,wordBytes,Nat.add_assoc] using selected
  have actual := loaded (5+i) byte picked
  simpa [show site+10+(5+i)=site+15+i by omega] using actual
/-- Both jump certificates and address bounds are extracted from the actual
compiler18-byte window at any bounded original source node. -/
theorem fullCompile_native_source_near_jumps_loaded {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site) :
    ∃ head tail reject,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧ site+18≤65536 ∧
      NativeGcRelativeJumpLoaded image st (site+12) (site+18) ∧ NativeGcRelativeJumpLoaded image st (site+15) reject := by
  obtain ⟨actual,reject,head,tail,cell,actualFound,rejectFound,base,bytes⟩ := fullCompile_nativeSourceCellRejectWindow compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have branch := nativeSourceCellRejectBranchLoaded_of_code base bytes code
  have length := congrArg List.length bytes
  simp [wordBytes,relativeBytes] at length
  have bound : site+18≤65536 := by have := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  exact ⟨head,tail,reject,cell,rejectFound,bound,nativeSourceHeader_skip_loaded branch,nativeSourceHeader_reject_loaded branch⟩
end SlispCompiler.Correctness
