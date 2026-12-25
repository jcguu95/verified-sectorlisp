import SlispCompiler.Correctness.FullImageGetTokenKeyboardPostSpace
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
/- Actual post-keyboard CMP/JBE/E9 bytes from successful Full.compile.
Aided by Muse Spark and Codex. -/
/-- The exact compiler block beginning at READ's keyboard label. -/
def nativeGetTokenDelimiterBlock : List Asm :=
  [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],
    .call (Full.rawLabel 149),.bytes [0x3c,0x20],.branch .belowOrEqual 20,
    .bytes [0x3c,0x29],.branch .belowOrEqual 22,
    .bytes [0x80,0xfa,0x29],.branch .above 20,.label 22]

private def nativeBeforeGetTokenDelimiterBlock : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174),.label 9] ++ Full.stackGuard ++
      [movReg .di .cx,.label 20,.bytes [0x88,0xd0,0x3c,0x20],
        .branch .belowOrEqual 21,
        .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,
        .bytes [0xaa,0x96]]

private theorem resultMap_getTokenDelimiterBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenDelimiterBlock ++ nativeGetTokenDelimiterBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenDelimiterBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenDelimiterBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenDelimiterBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenDelimiterBlock ++ nativeGetTokenDelimiterBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenDelimiterBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenDelimiterBlock built

theorem buildNativeAssemblyBody_getTokenDelimiterBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenDelimiterBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenDelimiterBlock
  simpa [nativeBeforeGetTokenDelimiterBlock,nativeGetTokenDelimiterBlock,
    nativeConsHeapRouteHead,nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenDelimiterBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenDelimiterBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenDelimiterBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

/-- Actual AL<=41 and DL>41 trampolines and the exact label22 boundary. -/
theorem assemble_nativeGetToken_delimiter_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target next, lookupLabel labels 21 = .ok target ∧ lookupLabel labels 20 = .ok next ∧
      lookupLabel labels 22 = .ok (target+40) ∧ layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart+19)).take 10 =
        ([0x3c,0x29,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes (target+40) (target+29)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+29)).take 11 =
        ([0x80,0xfa,0x29,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+40)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenDelimiterBlock built
  have labelShape : items = before ++ .label 21 ::
      .bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5] :: .call (Full.rawLabel 149) ::
      .bytes [0x3c,0x20] :: .branch .belowOrEqual 20 :: .bytes [0x3c,0x29] ::
      .branch .belowOrEqual 22 :: .bytes [0x80,0xfa,0x29] :: .branch .above 20 :: .label 22 :: after := by
    simpa [nativeGetTokenDelimiterBlock,List.append_assoc] using shape
  let target := layout.codeStart+(before.map Asm.size).sum
  have found : lookupLabel labels 21 = .ok target := assemble_split_label_lookup labelShape assembled
  let front := before ++ [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],.call (Full.rawLabel 149),
    .bytes [0x3c,0x20],.branch .belowOrEqual 20]
  have firstShape : items = front ++ .bytes [0x3c,0x29] :: .branch .belowOrEqual 22 ::
      .bytes [0x80,0xfa,0x29] :: .branch .above 20 :: .label 22 :: after := by
    simpa [front,nativeGetTokenDelimiterBlock,List.append_assoc] using shape
  obtain ⟨site,finish,finishFound,sitePosition,_,first⟩ := assemble_literal_branch_prefix firstShape assembled
  have siteEq : site = target+19 := by rw [sitePosition];simp [front,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  let secondFront := front ++ [.bytes [0x3c,0x29],.branch .belowOrEqual 22]
  have secondShape : items = secondFront ++ .bytes [0x80,0xfa,0x29] :: .branch .above 20 :: .label 22 :: after := by
    simpa [secondFront,front,nativeGetTokenDelimiterBlock,List.append_assoc] using shape
  obtain ⟨secondSite,next,nextFound,secondPosition,_,second⟩ := assemble_literal_branch_prefix secondShape assembled
  have secondEq : secondSite = target+29 := by rw [secondPosition];simp [secondFront,front,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  let finishFront := secondFront ++ [.bytes [0x80,0xfa,0x29],.branch .above 20]
  have finishShape : items = finishFront ++ .label 22 :: after := by
    simpa [finishFront,secondFront,front,nativeGetTokenDelimiterBlock,List.append_assoc] using shape
  have finishLabel := assemble_split_label_lookup finishShape assembled
  have finishPosition : layout.codeStart+(finishFront.map Asm.size).sum = target+40 := by
    simp [finishFront,secondFront,front,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  rw [finishPosition] at finishLabel
  have finishEq : finish = target+40 := by rw [finishLabel] at finishFound;exact (Except.ok.inj finishFound).symm
  subst finish
  have firstRelative : site-layout.codeStart = target-layout.codeStart+19 := by rw [siteEq];simp [target];omega
  have secondRelative : secondSite-layout.codeStart = target-layout.codeStart+29 := by rw [secondEq];simp [target];omega
  rw [firstRelative] at first
  rw [secondRelative] at second
  exact ⟨target,next,found,nextFound,finishLabel,by simp [target],
    by simpa [siteEq,branchOpcode,Nat.add_assoc] using first,
    by simpa [secondEq,branchOpcode,Nat.add_assoc] using second⟩

def NativeGetTokenDelimiterProvenance (image : Image) : Prop :=
  ∃ target next, lookupLabel image.labels 21 = .ok target ∧ lookupLabel image.labels 20 = .ok next ∧
    lookupLabel image.labels 22 = .ok (target+40) ∧ image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart+19)).take 10 =
      ([0x3c,0x29,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes (target+40) (target+29)).map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+29)).take 11 =
      ([0x80,0xfa,0x29,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+40)).map (BitVec.ofNat 8)
private theorem compileImage_delimiter_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGetTokenDelimiterProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenDelimiterProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeGetToken_delimiter_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled

theorem fullCompile_getToken_delimiter_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeGetTokenDelimiterProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_delimiter_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_getTokenDelimiterBlock
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_delimiter_bytes
#print axioms SlispCompiler.Correctness.fullCompile_getToken_delimiter_bytes
