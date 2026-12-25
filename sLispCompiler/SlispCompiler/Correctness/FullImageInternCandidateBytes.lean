import SlispCompiler.Correctness.FullImageInternPreparationBytes
import SlispCompiler.Correctness.FullImageGetTokenDelimiterBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
/- Actual Intern candidate reload/compare/branch bytes, aided by Muse Spark and Codex. -/
/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeInternCandidateBody : List Asm :=
  [popReg .si,pushReg .si,movReg .cx .bp,movReg .ax .di,.bytes [0x38,0x3d],.branch .equal 32]
def nativeInternCandidateHead : List Asm := [.label 12] ++ Full.stackGuard ++
  nativeInternPreparationBody ++ [.label 30] ++ nativeInternCandidateBody
private def nativeBeforeInternCandidateHead : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174)] ++ nativeGetTokenHead ++
    [.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21,
     .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0xaa,0x96],
     .label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],.call (Full.rawLabel 149),
     .bytes [0x3c,0x20],.branch .belowOrEqual 20,
     .bytes [0x3c,0x29],.branch .belowOrEqual 22,
     .bytes [0x80,0xfa,0x29],.branch .above 20,.label 22,
     .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0x88,0x3d,0x96,0xc3]]

private theorem resultMap_internCandidateHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeInternCandidateHead ++ nativeInternCandidateHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeInternCandidateHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeInternCandidateHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_internCandidateHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeInternCandidateHead ++ nativeInternCandidateHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeInternCandidateHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_internCandidateHead built

theorem buildNativeAssemblyBody_internCandidateHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternCandidateHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_internCandidateHead
  simpa [nativeBeforeInternCandidateHead,nativeInternCandidateHead,nativeInternPreparationBody,nativeInternCandidateBody,nativeGetTokenHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_internCandidateHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternCandidateHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_internCandidateHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeIntern_candidate_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target next, lookupLabel labels 30=.ok target ∧ lookupLabel labels 32=.ok next ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart)).take 1=[0x5e].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+1)).take 1=[0x56].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+2)).take 2=[0x89,0xe9].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+4)).take 2=[0x89,0xf8].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+6)).take 10=
        ([0x38,0x3d,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+16)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internCandidateHead built
  let leading := before++[.label 12]++Full.stackGuard++nativeInternPreparationBody
  let target := layout.codeStart+(leading.map Asm.size).sum
  let front := leading++[.label 30]
  have labelShape : items=leading++ .label 30 :: (nativeInternCandidateBody++after) := by
    simpa [leading,nativeInternCandidateHead,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  have shape0 : items=(front)++ .bytes [0x5e] :: ([pushReg .si,movReg .cx .bp,movReg .ax .di,.bytes [0x38,0x3d],.branch .equal 32]++after) := by
    simpa [front,leading,nativeInternCandidateHead,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,List.append_assoc] using shape
  obtain ⟨site0,position0,_,window0⟩ := assemble_unlabelled_literal_bytes shape0 assembled
  have site0Eq : site0=target+0 := by
    rw [position0]
    simp [target,front,Asm.size]
  have relative0 : site0-layout.codeStart=target-layout.codeStart+0 := by
    rw [site0Eq];dsimp [target] <;> omega
  have shape1 : items=(front++[popReg .si])++ .bytes [0x56] :: ([movReg .cx .bp,movReg .ax .di,.bytes [0x38,0x3d],.branch .equal 32]++after) := by
    simpa [front,leading,nativeInternCandidateHead,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,List.append_assoc] using shape
  obtain ⟨site1,position1,_,window1⟩ := assemble_unlabelled_literal_bytes shape1 assembled
  have site1Eq : site1=target+1 := by
    rw [position1]
    simp [target,front,Asm.size,popReg,registerCode,Nat.add_assoc]
  have relative1 : site1-layout.codeStart=target-layout.codeStart+1 := by
    rw [site1Eq];dsimp [target] <;> omega
  have shape2 : items=(front++[popReg .si,pushReg .si])++ .bytes [0x89,0xe9] :: ([movReg .ax .di,.bytes [0x38,0x3d],.branch .equal 32]++after) := by
    simpa [front,leading,nativeInternCandidateHead,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,List.append_assoc] using shape
  obtain ⟨site2,position2,_,window2⟩ := assemble_unlabelled_literal_bytes shape2 assembled
  have site2Eq : site2=target+2 := by
    rw [position2]
    simp [target,front,Asm.size,popReg,pushReg,registerCode,Nat.add_assoc]
  have relative2 : site2-layout.codeStart=target-layout.codeStart+2 := by
    rw [site2Eq];dsimp [target] <;> omega
  have shape3 : items=(front++[popReg .si,pushReg .si,movReg .cx .bp])++ .bytes [0x89,0xf8] :: ([.bytes [0x38,0x3d],.branch .equal 32]++after) := by
    simpa [front,leading,nativeInternCandidateHead,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,List.append_assoc] using shape
  obtain ⟨site3,position3,_,window3⟩ := assemble_unlabelled_literal_bytes shape3 assembled
  have site3Eq : site3=target+4 := by
    rw [position3]
    simp [target,front,Asm.size,popReg,pushReg,movReg,registerCode,Nat.add_assoc]
  have relative3 : site3-layout.codeStart=target-layout.codeStart+4 := by
    rw [site3Eq];dsimp [target] <;> omega
  let compareFront := front++[popReg .si,pushReg .si,movReg .cx .bp,movReg .ax .di]
  have compareShape : items=compareFront++ .bytes [0x38,0x3d] :: .branch .equal 32 :: after := by
    simpa [compareFront,front,leading,nativeInternCandidateHead,nativeInternCandidateBody,List.append_assoc] using shape
  obtain ⟨site,next,nextFound,position,_,window⟩ := assemble_literal_branch_prefix compareShape assembled
  have siteEq : site=target+6 := by
    rw [position];simp [compareFront,front,target,popReg,pushReg,movReg,registerCode,Asm.size,Nat.add_assoc]
  have relative : site-layout.codeStart=target-layout.codeStart+6 := by rw [siteEq];dsimp [target] <;> omega
  rw [relative] at window
  exact ⟨target,next,found,nextFound,by simp [target],by simpa [relative0] using window0,
    by simpa [relative1] using window1,by simpa [relative2] using window2,by simpa [relative3] using window3,
    by simpa [siteEq,branchOpcode,Nat.add_assoc] using window⟩

def NativeInternCandidateProvenance (image : Image) : Prop :=
    ∃ target next, lookupLabel image.labels 30=.ok target ∧ lookupLabel image.labels 32=.ok next ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart)).take 1=[0x5e].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+1)).take 1=[0x56].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+2)).take 2=[0x89,0xe9].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+4)).take 2=[0x89,0xf8].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+6)).take 10=
        ([0x38,0x3d,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+16)).map (BitVec.ofNat 8)

theorem compileImage_nativeInternCandidate_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternCandidateProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternCandidateProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeIntern_candidate_bytes]

theorem fullCompile_nativeInternCandidateCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeInternCandidateProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeInternCandidate_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_internCandidateHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_internCandidateHead
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_candidate_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternCandidateCode
