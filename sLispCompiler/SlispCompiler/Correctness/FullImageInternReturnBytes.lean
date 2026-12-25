import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageGetTokenDelimiterBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
/- Actual Intern candidate reload/compare/branch bytes, aided by Muse Spark and Codex. -/
/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeInternBeforeReturn33 (layout : Layout) : List Asm :=
  nativeInternCandidateBody ++ [.bytes [0xf3,0xa6],.branch .equal 33,
    .bytes [0x4f,0x31,0xc0],.label 31,.bytes [0xae],.branch .notEqual 31,.jump 30,
    .label 32,pushReg .ax,movReg .ax .di,aluReg .add .ax .cx,.branch .below 11,
    cmpAx layout.symbolLimit,.branch .above 11,popReg .ax,.bytes [0xf3,0xa4]]
def nativeInternReturnBody (layout : Layout) : List Asm :=
  nativeInternBeforeReturn33 layout ++ [.label 33,popReg .cx,.bytes [0xc3]]
def nativeInternReturnHead (layout : Layout) : List Asm := [.label 12] ++ Full.stackGuard ++
  nativeInternPreparationBody ++ [.label 30] ++ nativeInternReturnBody layout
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

private theorem resultMap_internReturnHead {layout : Layout} {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeInternCandidateHead ++ (nativeInternReturnHead layout) ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ (nativeInternReturnHead layout) ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeInternCandidateHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_internReturnHead {layout : Layout} {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeInternCandidateHead ++ (nativeInternReturnHead layout) ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ (nativeInternReturnHead layout) ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_internReturnHead built

theorem buildNativeAssemblyBody_internReturnHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ (nativeInternReturnHead layout) ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_internReturnHead
  simpa [nativeBeforeInternCandidateHead,nativeInternReturnHead,nativeInternPreparationBody,nativeInternReturnBody,nativeInternBeforeReturn33,nativeInternCandidateBody,nativeGetTokenHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_internReturnHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ (nativeInternReturnHead layout) ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_internReturnHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeIntern_return_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target,lookupLabel labels 33=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart)).take 1=[0x59].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+1)).take 1=[0xc3].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internReturnHead built
  let leading := before++[.label 12]++Full.stackGuard++nativeInternPreparationBody++
    [.label 30]++nativeInternBeforeReturn33 layout
  let target := layout.codeStart+(leading.map Asm.size).sum
  let front := leading++[.label 33]
  have labelShape : items=leading++ .label 33 :: ([popReg .cx,.bytes [0xc3]]++after) := by
    simpa [leading,nativeInternReturnHead,nativeInternReturnBody,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  have popShape : items=front++ .bytes [0x59] :: ([.bytes [0xc3]]++after) := by
    simpa [front,leading,nativeInternReturnHead,nativeInternReturnBody,popReg,registerCode,List.append_assoc] using shape
  obtain ⟨popSite,popPosition,_,popWindow⟩ := assemble_unlabelled_literal_bytes popShape assembled
  have popEq : popSite=target := by rw [popPosition];simp [target,front,Asm.size]
  have retShape : items=(front++[popReg .cx])++ .bytes [0xc3] :: after := by
    simpa [front,leading,nativeInternReturnHead,nativeInternReturnBody,List.append_assoc] using shape
  obtain ⟨retSite,retPosition,_,retWindow⟩ := assemble_unlabelled_literal_bytes retShape assembled
  have retEq : retSite=target+1 := by rw [retPosition];simp [target,front,popReg,registerCode,Asm.size,Nat.add_assoc]
  have relative : retSite-layout.codeStart=target-layout.codeStart+1 := by rw [retEq];dsimp [target] <;> omega
  exact ⟨target,found,by simp [target],by simpa [popEq] using popWindow,by simpa [relative] using retWindow⟩

def NativeInternReturnProvenance (image : Image) : Prop :=
    ∃ target,lookupLabel image.labels 33=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart)).take 1=[0x59].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+1)).take 1=[0xc3].map (BitVec.ofNat 8)

theorem compileImage_nativeInternReturn_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternReturnProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternReturnProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeIntern_return_bytes]

theorem fullCompile_nativeInternReturnCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeInternReturnProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_nativeInternReturn_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_internReturnHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_internReturnHead
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_return_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternReturnCode
