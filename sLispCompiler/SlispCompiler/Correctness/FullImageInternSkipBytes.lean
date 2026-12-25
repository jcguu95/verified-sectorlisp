import SlispCompiler.Correctness.FullImageInternReturnBytes
import SlispCompiler.Correctness.FullImageAssemblerEncodedWindow
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
/- Actual mismatch and scan-loop bytes; aided by Muse Spark and Codex. -/
theorem assemble_nativeIntern_skip_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels 30=.ok target ∧ lookupLabel labels 31=.ok (target+29) ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart+26)).take 3=[0x4f,0x31,0xc0].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+29)).take 9=
        ([0xae,0x75,3,0xe9,3,0,0xe9]++relativeBytes (target+29) (target+38)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+38)).take 3=
        ([0xe9]++relativeBytes target (target+41)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internReturnHead built
  let leading := before++[.label 12]++Full.stackGuard++nativeInternPreparationBody
  let target := layout.codeStart+(leading.map Asm.size).sum
  let rest := [.label 32,pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,.branch .below 11,
    cmpAx layout.symbolLimit,.branch .above 11,popReg .ax,.bytes [0xf3,0xa4],.label 33,popReg .cx,.bytes [0xc3]]++after
  let front := leading++[.label 30]++nativeInternCandidateBody++[.bytes [0xf3,0xa6],.branch .equal 33]
  have label30Shape : items=leading++ .label 30 :: (nativeInternReturnBody layout++after) := by
    simpa [leading,nativeInternReturnHead,List.append_assoc] using shape
  have found30 := assemble_split_label_lookup label30Shape assembled
  have decShape : items=front++ .bytes [0x4f,0x31,0xc0] ::
      ([.label 31,.bytes [0xae],.branch .notEqual 31,.jump 30]++rest) := by
    simpa [front,leading,rest,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,
      List.append_assoc] using shape
  obtain ⟨decSite,decPosition,_,decWindow⟩ := assemble_unlabelled_literal_bytes decShape assembled
  have decEq : decSite=target+26 := by
    rw [decPosition];simp [front,target,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,Asm.size,Nat.add_assoc]
  have decRelative : decSite-layout.codeStart=target-layout.codeStart+26 := by rw [decEq];dsimp [target] <;> omega
  let before31 := front++[.bytes [0x4f,0x31,0xc0]]
  let scanFront := before31++[.label 31]
  have label31Shape : items=before31++ .label 31 :: ([.bytes [0xae],.branch .notEqual 31,.jump 30]++rest) := by
    simpa [before31,List.append_assoc] using decShape
  have found31 := assemble_split_label_lookup label31Shape assembled
  have target31Eq : layout.codeStart+(before31.map Asm.size).sum=target+29 := by
    simp [before31,front,target,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,Asm.size,Nat.add_assoc]
  have scanShape : items=scanFront++ .bytes [0xae] :: .branch .notEqual 31 :: (.jump 30 :: rest) := by
    simpa [scanFront,List.append_assoc] using label31Shape
  obtain ⟨scanSite,next,nextFound,scanPosition,_,scanWindow⟩ := assemble_literal_branch_prefix scanShape assembled
  have scanEq : scanSite=target+29 := by rw [scanPosition];simpa [scanFront,Asm.size] using target31Eq
  have nextEq : next=target+29 := by
    rw [target31Eq] at found31
    rw [found31] at nextFound
    exact (Except.ok.inj nextFound).symm
  have scanRelative : scanSite-layout.codeStart=target-layout.codeStart+29 := by rw [scanEq];dsimp [target] <;> omega
  rw [scanRelative] at scanWindow
  let jumpFront := scanFront++[.bytes [0xae],.branch .notEqual 31]
  have jumpShape : items=jumpFront++ .jump 30 :: rest := by simpa [jumpFront,List.append_assoc] using scanShape
  have jumpEq : layout.codeStart+(jumpFront.map Asm.size).sum=target+38 := by
    simp [jumpFront,scanFront,before31,front,target,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,Asm.size,Nat.add_assoc]
  have encoded : encodeAsm labels (layout.codeStart+(jumpFront.map Asm.size).sum) (.jump 30)=
      .ok ([0xe9]++relativeBytes target (target+41)) := by
    rw [jumpEq]
    simp only [encodeAsm,found30]
    rfl
  have jumpWindow := assemble_encoded_occurrence_bytes jumpShape encoded assembled
  have jumpRelative : (jumpFront.map Asm.size).sum=target-layout.codeStart+38 := by
    dsimp [target] at jumpEq ⊢;omega
  rw [jumpRelative] at jumpWindow
  rw [target31Eq] at found31
  exact ⟨target,found30,found31,by simp [target],by simpa [decRelative] using decWindow,
    by simpa [scanEq,nextEq,branchOpcode,Nat.add_assoc] using scanWindow,
    by simpa [relativeBytes,wordBytes] using jumpWindow⟩

def NativeInternSkipProvenance (image : Image) : Prop :=
    ∃ target,lookupLabel image.labels 30=.ok target ∧ lookupLabel image.labels 31=.ok (target+29) ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart+26)).take 3=[0x4f,0x31,0xc0].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+29)).take 9=
        ([0xae,0x75,3,0xe9,3,0,0xe9]++relativeBytes (target+29) (target+38)).map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+38)).take 3=
        ([0xe9]++relativeBytes target (target+41)).map (BitVec.ofNat 8)

theorem compileImage_nativeInternSkip_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternSkipProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternSkipProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeIntern_skip_bytes]
theorem fullCompile_nativeInternSkipCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeInternSkipProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeInternSkip_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_skip_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternSkipCode
