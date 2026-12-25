import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageGetTokenDelimiterBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
/- Actual Intern candidate reload/compare/branch bytes, aided by Muse Spark and Codex. -/
/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeInternCompareBody : List Asm :=
  nativeInternCandidateBody ++ [.bytes [0xf3,0xa6],.branch .equal 33]
def nativeInternCompareHead : List Asm := [.label 12] ++ Full.stackGuard ++
  nativeInternPreparationBody ++ [.label 30] ++ nativeInternCompareBody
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

private theorem resultMap_internCompareHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeInternCandidateHead ++ nativeInternCompareHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeInternCompareHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeInternCandidateHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_internCompareHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeInternCandidateHead ++ nativeInternCompareHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeInternCompareHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_internCompareHead built

theorem buildNativeAssemblyBody_internCompareHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternCompareHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_internCompareHead
  simpa [nativeBeforeInternCandidateHead,nativeInternCompareHead,nativeInternPreparationBody,nativeInternCompareBody,nativeInternCandidateBody,nativeGetTokenHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_internCompareHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternCompareHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_internCompareHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeIntern_compare_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target next,lookupLabel labels 30=.ok target ∧ lookupLabel labels 33=.ok next ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart+16)).take 10=
        ([0xf3,0xa6,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+26)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internCompareHead built
  let leading := before++[.label 12]++Full.stackGuard++nativeInternPreparationBody
  let target := layout.codeStart+(leading.map Asm.size).sum
  have labelShape : items=leading++ .label 30 :: (nativeInternCompareBody++after) := by
    simpa [leading,nativeInternCompareHead,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  let front := leading++[.label 30]++nativeInternCandidateBody
  have compareShape : items=front++ .bytes [0xf3,0xa6] :: .branch .equal 33 :: after := by
    simpa [front,leading,nativeInternCompareHead,nativeInternCompareBody,List.append_assoc] using shape
  obtain ⟨site,next,nextFound,position,_,window⟩ := assemble_literal_branch_prefix compareShape assembled
  have siteEq : site=target+16 := by
    rw [position]
    simp [front,target,nativeInternCandidateBody,popReg,pushReg,movReg,registerCode,Asm.size,Nat.add_assoc]
  have relative : site-layout.codeStart=target-layout.codeStart+16 := by
    rw [siteEq];dsimp [target] <;> omega
  rw [relative] at window
  exact ⟨target,next,found,nextFound,by simp [target],by simpa [siteEq,branchOpcode,Nat.add_assoc] using window⟩

def NativeInternCompareProvenance (image : Image) : Prop :=
    ∃ target next,lookupLabel image.labels 30=.ok target ∧ lookupLabel image.labels 33=.ok next ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart+16)).take 10=
        ([0xf3,0xa6,0x74,3,0xe9,3,0,0xe9]++relativeBytes next (target+26)).map (BitVec.ofNat 8)

theorem compileImage_nativeInternCompare_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternCompareProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternCompareProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeIntern_compare_bytes]

theorem fullCompile_nativeInternCompareCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeInternCompareProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeInternCompare_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_internCompareHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_internCompareHead
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_compare_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternCompareCode
