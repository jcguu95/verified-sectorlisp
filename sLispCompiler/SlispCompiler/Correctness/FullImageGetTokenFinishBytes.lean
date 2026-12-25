import SlispCompiler.Correctness.FullImageGetTokenKeyboardDecision
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
/- Actual post-keyboard CMP/JBE/E9 bytes from successful Full.compile.
Aided by Muse Spark and Codex. -/
/-- The exact compiler block beginning at READ's keyboard label. -/
def nativeGetTokenFinishBlock : List Asm :=
  [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],
    .call (Full.rawLabel 149),.bytes [0x3c,0x20],.branch .belowOrEqual 20,
    .bytes [0x3c,0x29],.branch .belowOrEqual 22,
    .bytes [0x80,0xfa,0x29],.branch .above 20,.label 22,
    .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0x88,0x3d,0x96,0xc3]]

private def nativeBeforeGetTokenFinishBlock : List Asm :=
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

private theorem resultMap_getTokenFinishBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenFinishBlock ++ nativeGetTokenFinishBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenFinishBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenFinishBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenFinishBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenFinishBlock ++ nativeGetTokenFinishBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenFinishBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenFinishBlock built

theorem buildNativeAssemblyBody_getTokenFinishBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenFinishBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenFinishBlock
  simpa [nativeBeforeGetTokenFinishBlock,nativeGetTokenFinishBlock,
    nativeConsHeapRouteHead,nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenFinishBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenFinishBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenFinishBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

/-- Exact label22 guard, terminal byte write, exchange and RET bytes. -/
theorem assemble_nativeGetToken_finish_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target error, lookupLabel labels 22 = .ok target ∧ lookupLabel labels 2 = .ok error ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 12 =
        ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+12)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+12)).take 4 = [0x88,0x3d,0x96,0xc3].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenFinishBlock built
  let front := before ++ [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],.call (Full.rawLabel 149),
    .bytes [0x3c,0x20],.branch .belowOrEqual 20,.bytes [0x3c,0x29],.branch .belowOrEqual 22,
    .bytes [0x80,0xfa,0x29],.branch .above 20]
  have labelShape : items = front ++ .label 22 :: .bytes [0x3b,0x3e,0xfe,0xff] ::
      .branch .above 2 :: .bytes [0x88,0x3d,0x96,0xc3] :: after := by
    simpa [front,nativeGetTokenFinishBlock,List.append_assoc] using shape
  obtain ⟨target,error,found,errorFound,base,_,_,whole⟩ := assemble_label_literal_branch_prefix labelShape assembled
  have targetPosition : target = layout.codeStart+(front.map Asm.size).sum := by
    have actual := assemble_split_label_lookup labelShape assembled
    rw [found] at actual
    exact Except.ok.inj actual
  let tailFront := front ++ [.label 22,.bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2]
  have tailShape : items = tailFront ++ .bytes [0x88,0x3d,0x96,0xc3] :: after := by
    simpa [tailFront,front,nativeGetTokenFinishBlock,List.append_assoc] using shape
  obtain ⟨site,sitePosition,_,tail⟩ := assemble_unlabelled_literal_bytes tailShape assembled
  have siteEq : site = target+12 := by
    rw [sitePosition,targetPosition];simp [tailFront,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have relative : site-layout.codeStart = target-layout.codeStart+12 := by rw [siteEq];omega
  exact ⟨target,error,found,errorFound,base,by simpa [branchOpcode,Nat.add_assoc] using whole,
    by simpa [relative] using tail⟩

def NativeGetTokenFinishProvenance (image : Image) : Prop :=
  ∃ target error, lookupLabel image.labels 22 = .ok target ∧ lookupLabel image.labels 2 = .ok error ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 12 =
      ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+12)).map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+12)).take 4 = [0x88,0x3d,0x96,0xc3].map (BitVec.ofNat 8)
private theorem compileImage_finish_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGetTokenFinishProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenFinishProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeGetToken_finish_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled

theorem fullCompile_getToken_finish_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeGetTokenFinishProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_finish_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_getTokenFinishBlock
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_finish_bytes
#print axioms SlispCompiler.Correctness.fullCompile_getToken_finish_bytes
