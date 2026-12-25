import SlispCompiler.Correctness.FullImageGetTokenSourceInitialization

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Actual relocated lookahead and space comparison block.
Aided by Muse Spark and Codex. -/
def nativeGetTokenLookBlock : List Asm :=
  [.label 20,.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21]

private def nativeBeforeGetTokenLookBlock : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174),.label 9] ++ Full.stackGuard ++ [movReg .di .cx]

private theorem resultMap_getTokenLookBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenLookBlock ++ nativeGetTokenLookBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenLookBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenLookBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenLookBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenLookBlock ++ nativeGetTokenLookBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenLookBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenLookBlock built

theorem buildNativeAssemblyBody_getTokenLookBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenLookBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenLookBlock
  simpa [nativeBeforeGetTokenLookBlock,nativeGetTokenLookBlock,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenLookBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenLookBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenLookBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩


/-- Successful assembly emits the real lookahead bytes and JBE trampoline. -/
theorem assemble_nativeGetToken_look_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target next, lookupLabel labels 20 = .ok target ∧ lookupLabel labels 21 = .ok next ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 4 = [0x88,0xd0,0x3c,0x20].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take 12 =
        ([0x88,0xd0,0x3c,0x20,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+12)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenLookBlock built
  have literalShape : items = before ++ .label 20 :: .bytes [0x88,0xd0,0x3c,0x20] ::
      .branch .belowOrEqual 21 :: after := by simpa [nativeGetTokenLookBlock,List.append_assoc] using shape
  obtain ⟨target,next,found,nextFound,base,_,_,whole⟩ := assemble_label_literal_branch_prefix literalShape assembled
  have first := congrArg (List.take 4) whole
  refine ⟨target,next,found,nextFound,base,?_,?_⟩
  · simpa [List.take_take] using first
  · simpa [branchOpcode,Nat.add_assoc] using whole

def NativeGetTokenLookProvenance (image : Image) : Prop :=
  ∃ target next, lookupLabel image.labels 20 = .ok target ∧ lookupLabel image.labels 21 = .ok next ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 4 = [0x88,0xd0,0x3c,0x20].map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart)).take 12 =
      ([0x88,0xd0,0x3c,0x20,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+12)).map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
private theorem compileImage_look_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGetTokenLookProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenLookProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeGetToken_look_bytes]

/-- Uniform real compiler provenance; no legacy RuntimeCodeLoaded premise. -/
theorem fullCompile_getToken_look_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeGetTokenLookProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_look_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_getTokenLookBlock
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_look_bytes
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_bytes
