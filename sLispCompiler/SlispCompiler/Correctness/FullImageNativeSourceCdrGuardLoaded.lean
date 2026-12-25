import SlispCompiler.Correctness.FullImageNativeSourcePopBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual second CMP/JNE bytes reuse the existing decoder at logical base
sourceSite+15, preserving physical CMP+22/JNE+25/E9+27/+30 addresses. -/
theorem fullCompile_native_source_cdr_guard_loaded {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site) :
    ∃ head tail reject,image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      site+37≤65536 ∧ NativeSourceCellCmpLoaded image st (site+15) tail ∧ NativeSourceCellRejectBranchLoaded image st (site+15) reject := by
  obtain ⟨actual,reject,head,tail,cell,actualFound,rejectFound,base,window⟩ := fullCompile_nativeSourceCdrCompareWindow compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨h,t,c,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound code found
  have cmpWindow : (image.code.drop (site+22-image.layout.codeStart)).take 3=(nativeSourceCellCmpBytes tail).map (BitVec.ofNat 8) := by
    have h := congrArg (fun bytes : List Byte => bytes.take 3) window
    simpa [List.take_take,nativeSourceCellCmpBytes,wordBytes] using h
  have cmpLiteral : NativeSourceLiteralLoaded image st (site+22) (nativeSourceCellCmpBytes tail) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [nativeSourceCellCmpBytes,wordBytes] using cmpWindow) code
  have cmp : NativeSourceCellCmpLoaded image st (site+15) tail := by
    intro i byte selected
    simpa [Nat.add_assoc] using cmpLiteral i byte selected
  have branch : NativeSourceCellRejectBranchLoaded image st (site+15) reject := by
    intro i byte selected
    have inside : i<8 := by
      have := (List.getElem?_eq_some_iff.mp selected).1
      simpa [nativeSourceCellRejectBranchBytes,relativeBytes,wordBytes] using this
    have h := congrArg (fun bytes : List Byte => bytes[3+i]?) window
    have pos : 3+i<11 := by omega
    simp only [List.getElem?_take,pos,if_pos,List.getElem?_drop] at h
    let cmpPrefix := [0x3d]++wordBytes (pointerWord tail)
    have cmpPrefixLength : (cmpPrefix.map (BitVec.ofNat 8)).length=3 := by simp [cmpPrefix,wordBytes]
    have fullEq : ([0x3d]++wordBytes (pointerWord tail)++[0x75,3,0xe9,3,0,0xe9]++relativeBytes reject (site+33))=
        cmpPrefix++nativeSourceCellRejectBranchBytes (site+15) reject := by
      simp [cmpPrefix,nativeSourceCellRejectBranchBytes,Nat.add_assoc,List.append_assoc]
    have picked : ((cmpPrefix++nativeSourceCellRejectBranchBytes (site+15) reject).map (BitVec.ofNat 8))[3+i]?=some byte := by
      rw [List.map_append,List.getElem?_append_right]
      · simpa [cmpPrefixLength] using selected
      · simp [cmpPrefixLength]
    rw [fullEq,picked] at h
    have memory := code (site+22-image.layout.codeStart+(3+i)) byte h
    have address : image.layout.codeStart+(site+22-image.layout.codeStart+(3+i))=site+15+10+i := by omega
    simpa [address] using memory
  exact ⟨head,tail,reject,cell,rejectFound,bound,cmp,branch⟩
end SlispCompiler.Correctness
