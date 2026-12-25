import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Original keyboard entry and relocated echo call; aided by Muse Spark and Codex. -/
def nativeRead21KeyboardHead : List Asm :=
  [.label 21,.bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5],.call (Full.rawLabel 149)]

private def nativeBeforeRead21KeyboardHead : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174),.label 9] ++ Full.stackGuard ++
      [movReg .di .cx,.label 20,.bytes [0x88,0xd0,0x3c,0x20],
       .branch .belowOrEqual 21,.bytes [0x3b,0x3e,0xfe,0xff],
       .branch .above 2,.bytes [0xaa,0x96]]

private theorem resultMap_read21KeyboardHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeRead21KeyboardHead ++ nativeRead21KeyboardHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeRead21KeyboardHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeRead21KeyboardHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_read21KeyboardHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeRead21KeyboardHead ++ nativeRead21KeyboardHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeRead21KeyboardHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_read21KeyboardHead built

theorem buildNativeAssemblyBody_read21KeyboardHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead21KeyboardHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_read21KeyboardHead
  simpa [nativeBeforeRead21KeyboardHead,nativeRead21KeyboardHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_read21KeyboardHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead21KeyboardHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_read21KeyboardHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩



theorem assemble_nativeRead21_keyboard_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target echo, lookupLabel labels 21=.ok target ∧
      lookupLabel labels (Full.rawLabel 149)=.ok echo ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart)).take 9=
        ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
          relativeBytes echo (target+9)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_read21KeyboardHead built
  have headShape : items=before ++ .label 21 ::
      .bytes [0x31,0xc0,0xcd,0x16,0x89,0xc5] :: .call (Full.rawLabel 149) :: after := by
    simpa [nativeRead21KeyboardHead,List.append_assoc] using shape
  obtain ⟨target,echo,found,echoFound,base,window⟩ :=
    assemble_label_literal_call_prefix headShape assembled
  exact ⟨target,echo,found,echoFound,base,by simpa [Nat.add_assoc] using window⟩

def NativeRead21KeyboardProvenance (image : Image) : Prop :=
  ∃ target echo,lookupLabel image.labels 21=.ok target ∧
    lookupLabel image.labels (Full.rawLabel 149)=.ok echo ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9=
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++
        relativeBytes echo (target+9)).map (BitVec.ofNat 8)
set_option maxHeartbeats 1000000 in
private theorem compileImage_read21_keyboard_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeRead21KeyboardProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeRead21KeyboardProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeRead21_keyboard_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled

/-- Uniform nine-byte entry provenance for every successful full compilation. -/
theorem fullCompile_read21_keyboard_bytes {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeRead21KeyboardProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_read21_keyboard_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_read21KeyboardHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_read21KeyboardHead
#print axioms SlispCompiler.Correctness.assemble_nativeRead21_keyboard_bytes
#print axioms SlispCompiler.Correctness.fullCompile_read21_keyboard_bytes
