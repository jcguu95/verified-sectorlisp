import SlispCompiler.Correctness.FullImageGetTokenSourceKeyboardDi
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
/- Actual post-keyboard CMP/JBE/E9 bytes from successful Full.compile.
Aided by Muse Spark and Codex. -/
/-- The exact compiler block beginning at READ's keyboard label. -/
def nativeGetTokenPostSpaceBlock : List Asm :=
  [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],
    .call (Full.rawLabel 149),.bytes [0x3c,0x20],.branch .belowOrEqual 20]

private def nativeBeforeGetTokenPostSpaceBlock : List Asm :=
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

private theorem resultMap_getTokenPostSpaceBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenPostSpaceBlock ++ nativeGetTokenPostSpaceBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenPostSpaceBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenPostSpaceBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenPostSpaceBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenPostSpaceBlock ++ nativeGetTokenPostSpaceBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenPostSpaceBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenPostSpaceBlock built

theorem buildNativeAssemblyBody_getTokenPostSpaceBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenPostSpaceBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenPostSpaceBlock
  simpa [nativeBeforeGetTokenPostSpaceBlock,nativeGetTokenPostSpaceBlock,
    nativeConsHeapRouteHead,nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenPostSpaceBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenPostSpaceBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenPostSpaceBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeGetToken_post_space_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target next, lookupLabel labels 21 = .ok target ∧ lookupLabel labels 20 = .ok next ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart+9)).take 10 =
        ([0x3c,0x20,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+19)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenPostSpaceBlock built
  have labelShape : items = before ++ .label 21 ::
      .bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5] :: .call (Full.rawLabel 149) ::
      .bytes [0x3c,0x20] :: .branch .belowOrEqual 20 :: after := by
    simpa [nativeGetTokenPostSpaceBlock,List.append_assoc] using shape
  let target := layout.codeStart+(before.map Asm.size).sum
  have found : lookupLabel labels 21 = .ok target := assemble_split_label_lookup labelShape assembled
  let front := before ++ [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],.call (Full.rawLabel 149)]
  have literalShape : items = front ++ .bytes [0x3c,0x20] :: .branch .belowOrEqual 20 :: after := by
    simpa [front,nativeGetTokenPostSpaceBlock,List.append_assoc] using shape
  obtain ⟨site,next,nextFound,sitePosition,_,whole⟩ := assemble_literal_branch_prefix literalShape assembled
  have position : site = target+9 := by
    rw [sitePosition];simp [front,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have relative : site-layout.codeStart = target-layout.codeStart+9 := by rw [position];simp [target];omega
  rw [relative] at whole
  exact ⟨target,next,found,nextFound,by simp [target],by
    simpa [position,branchOpcode,Nat.add_assoc] using whole⟩

def NativeGetTokenPostSpaceProvenance (image : Image) : Prop :=
  ∃ target next, lookupLabel image.labels 21 = .ok target ∧ lookupLabel image.labels 20 = .ok next ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart+9)).take 10 =
      ([0x3c,0x20,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+19)).map (BitVec.ofNat 8)

private theorem compileImage_post_space_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGetTokenPostSpaceProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenPostSpaceProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeGetToken_post_space_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled

theorem fullCompile_getToken_post_space_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeGetTokenPostSpaceProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_post_space_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_getTokenPostSpaceBlock
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_post_space_bytes
#print axioms SlispCompiler.Correctness.fullCompile_getToken_post_space_bytes
