import SlispCompiler.Correctness.FullImageInternReturnBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
/- Actual native append guard/copy bytes; aided by Muse Spark and Codex. -/
def nativeInternAppendBody (layout : Layout) : List Asm :=
  [pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,.branch .below 11,
    cmpAx layout.symbolLimit,.branch .above 11,popReg .ax,.bytes [0xf3,0xa4]]
def NativeInternAppendProvenance (image : Image) : Prop :=
  ∃ target error returned,lookupLabel image.labels 32=.ok target ∧ lookupLabel image.labels 11=.ok error ∧
    lookupLabel image.labels 33=.ok returned ∧ returned=target+27 ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target-image.layout.codeStart)).take 1=[0x50].map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+1)).take 2=[0x89,0xf8].map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+3)).take 10=
      ([0x01,0xc8,0x72,3,0xe9,3,0,0xe9]++relativeBytes error (target+13)).map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+13)).take 11=
      ([0x3d]++wordBytes image.layout.symbolLimit++[0x77,3,0xe9,3,0,0xe9]++relativeBytes error (target+24)).map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+24)).take 1=[0x58].map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+25)).take 2=[0xf3,0xa4].map (BitVec.ofNat 8)
theorem assemble_nativeIntern_append_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target error returned,lookupLabel labels 32=.ok target ∧ lookupLabel labels 11=.ok error ∧
      lookupLabel labels 33=.ok returned ∧ returned=target+27 ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart)).take 1=[0x50].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+1)).take 2=[0x89,0xf8].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+3)).take 10=
        ([0x01,0xc8,0x72,3,0xe9,3,0,0xe9]++relativeBytes error (target+13)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+13)).take 11=
        ([0x3d]++wordBytes layout.symbolLimit++[0x77,3,0xe9,3,0,0xe9]++relativeBytes error (target+24)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+24)).take 1=[0x58].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+25)).take 2=[0xf3,0xa4].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internReturnHead built
  let leading := before++[.label 12]++Full.stackGuard++nativeInternPreparationBody++[.label 30]++
    nativeInternCandidateBody++[.bytes [0xf3,0xa6],.branch .equal 33,.bytes [0x4f,0x31,0xc0],
      .label 31,.bytes [0xae],.branch .notEqual 31,.jump 30]
  let front := leading++[.label 32]
  let tail := [.label 33,popReg .cx,.bytes [0xc3]]++after
  let body := nativeInternAppendBody layout
  let target := layout.codeStart+(leading.map Asm.size).sum
  have labelShape : items=leading++ .label 32 :: (body++tail) := by
    simpa [leading,body,tail,nativeInternAppendBody,nativeInternReturnHead,nativeInternReturnBody,
      nativeInternBeforeReturn33,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  have pushShape : items=(front)++ .bytes [0x50] :: ([movReg .ax .di,aluReg .add .ax .cx,.branch .below 11,cmpAx layout.symbolLimit,.branch .above 11,popReg .ax,.bytes [0xf3,0xa4]]++tail) := by
    simpa [front,body,target,nativeInternAppendBody,pushReg,popReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc,tail,leading,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,List.append_assoc] using shape
  obtain ⟨pushSite,pushPosition,_,pushWindow⟩ := assemble_unlabelled_literal_bytes pushShape assembled
  have pushEq : pushSite=target+0 := by rw [pushPosition];simp [front,target,Asm.size]
  have pushRelative : pushSite-layout.codeStart=target-layout.codeStart+0 := by rw [pushEq];dsimp [target] <;> omega
  rw [pushRelative] at pushWindow
  have moveShape : items=(front++[pushReg .ax])++ .bytes [0x89,0xf8] :: ([aluReg .add .ax .cx,.branch .below 11,cmpAx layout.symbolLimit,.branch .above 11,popReg .ax,.bytes [0xf3,0xa4]]++tail) := by
    simpa [front,body,target,nativeInternAppendBody,pushReg,popReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc,tail,leading,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,List.append_assoc] using shape
  obtain ⟨moveSite,movePosition,_,moveWindow⟩ := assemble_unlabelled_literal_bytes moveShape assembled
  have moveEq : moveSite=target+1 := by rw [movePosition];simp [front,target,pushReg,registerCode,Asm.size,Nat.add_assoc]
  have moveRelative : moveSite-layout.codeStart=target-layout.codeStart+1 := by rw [moveEq];dsimp [target] <;> omega
  rw [moveRelative] at moveWindow
  have popShape : items=(front++[pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,.branch .below 11,cmpAx layout.symbolLimit,.branch .above 11])++ .bytes [0x58] :: ([.bytes [0xf3,0xa4]]++tail) := by
    simpa [front,body,target,nativeInternAppendBody,pushReg,popReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc,tail,leading,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,List.append_assoc] using shape
  obtain ⟨popSite,popPosition,_,popWindow⟩ := assemble_unlabelled_literal_bytes popShape assembled
  have popEq : popSite=target+24 := by rw [popPosition];simp [front,target,pushReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc]
  have popRelative : popSite-layout.codeStart=target-layout.codeStart+24 := by rw [popEq];dsimp [target] <;> omega
  rw [popRelative] at popWindow
  have copyShape : items=(front++[pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,.branch .below 11,cmpAx layout.symbolLimit,.branch .above 11,popReg .ax])++ .bytes [0xf3,0xa4] :: ([]++tail) := by
    simpa [front,body,target,nativeInternAppendBody,pushReg,popReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc,tail,leading,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,List.append_assoc] using shape
  obtain ⟨copySite,copyPosition,_,copyWindow⟩ := assemble_unlabelled_literal_bytes copyShape assembled
  have copyEq : copySite=target+25 := by rw [copyPosition];simp [front,target,pushReg,popReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc]
  have copyRelative : copySite-layout.codeStart=target-layout.codeStart+25 := by rw [copyEq];dsimp [target] <;> omega
  rw [copyRelative] at copyWindow
  have addShape : items=(front++[pushReg .ax,movReg .ax .di])++
      .bytes [0x01,0xc8] :: .branch .below 11 ::
        ([cmpAx layout.symbolLimit,.branch .above 11,popReg .ax,.bytes [0xf3,0xa4]]++tail) := by
    simpa [front,leading,tail,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,
      aluReg,registerCode,List.append_assoc] using shape
  obtain ⟨addSite,error,errorFound,addPosition,_,addWindow⟩ := assemble_literal_branch_prefix addShape assembled
  have addEq : addSite=target+3 := by rw [addPosition];simp [front,target,pushReg,movReg,registerCode,Asm.size,Nat.add_assoc]
  have addRelative : addSite-layout.codeStart=target-layout.codeStart+3 := by rw [addEq];dsimp [target] <;> omega
  rw [addRelative] at addWindow
  have cmpShape : items=(front++[pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,.branch .below 11])++
      .bytes ([0x3d]++wordBytes layout.symbolLimit) :: .branch .above 11 ::
        ([popReg .ax,.bytes [0xf3,0xa4]]++tail) := by
    simpa [front,leading,tail,nativeInternReturnHead,nativeInternReturnBody,nativeInternBeforeReturn33,
      cmpAx,List.append_assoc] using shape
  obtain ⟨cmpSite,other,otherFound,cmpPosition,_,cmpWindow⟩ := assemble_literal_branch_prefix cmpShape assembled
  have sameError : other=error := by rw [errorFound] at otherFound;exact (Except.ok.inj otherFound).symm
  subst other
  have cmpEq : cmpSite=target+13 := by rw [cmpPosition];simp [front,target,pushReg,movReg,aluReg,registerCode,Asm.size,Nat.add_assoc]
  have cmpRelative : cmpSite-layout.codeStart=target-layout.codeStart+13 := by rw [cmpEq];dsimp [target] <;> omega
  rw [cmpRelative] at cmpWindow
  have returnShape : items=(front++body)++ .label 33 :: (popReg .cx :: .bytes [0xc3] :: after) := by
    simpa [front,body,tail,List.append_assoc] using labelShape
  have returnFound := assemble_split_label_lookup returnShape assembled
  have returnEq : layout.codeStart+((front++body).map Asm.size).sum=target+27 := by
    simp [front,body,target,nativeInternAppendBody,pushReg,popReg,movReg,aluReg,registerCode,cmpAx,wordBytes,Asm.size,Nat.add_assoc]
  rw [returnEq] at returnFound
  exact ⟨target,error,target+27,found,errorFound,returnFound,rfl,by simp [target],
    by simpa using pushWindow,by simpa using moveWindow,
    by simpa [addEq,branchOpcode,Nat.add_assoc] using addWindow,
    by simpa [cmpEq,branchOpcode,wordBytes,List.append_assoc,Nat.add_assoc] using cmpWindow,
    popWindow,copyWindow⟩
theorem compileImage_nativeInternAppend_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternAppendProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternAppendProvenance]
  intro u1 h1 u2 h2 u3 h3 u4 h4 u5 h5 asm built pair assembled
  rcases pair with ⟨bytes,labels⟩
  intro u6 h6 u7 h7 entry he exit hx heap hh stack hs runtime hr
  exact assemble_nativeIntern_append_bytes (layout := {source.layout with codeLimit := 65536}) built assembled
theorem fullCompile_nativeInternAppendCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeInternAppendProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeInternAppend_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_append_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternAppendCode
