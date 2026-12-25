import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Actual relocated buffer guard and STOSB/XCHG block.
Aided by Muse Spark and Codex. -/
def nativeRead20BufferGuardBlock : List Asm :=
  [.label 20,.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21,
    .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0xaa,0x96],.label 21]

private def nativeBeforeRead20BufferGuardBlock : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174),.label 9] ++ Full.stackGuard ++ [movReg .di .cx]

private theorem resultMap_read20BufferGuardBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeRead20BufferGuardBlock ++ nativeRead20BufferGuardBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeRead20BufferGuardBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeRead20BufferGuardBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_read20BufferGuardBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeRead20BufferGuardBlock ++ nativeRead20BufferGuardBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeRead20BufferGuardBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_read20BufferGuardBlock built

theorem buildNativeAssemblyBody_read20BufferGuardBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead20BufferGuardBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_read20BufferGuardBlock
  simpa [nativeBeforeRead20BufferGuardBlock,nativeRead20BufferGuardBlock,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_read20BufferGuardBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead20BufferGuardBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_read20BufferGuardBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩



/-- Actual buffer CMP/JA/E9 bytes come from the successful original assembly. -/
theorem assemble_nativeRead20_buffer_guard_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target error, lookupLabel labels 20=.ok target ∧ lookupLabel labels 2=.ok error ∧
      layout.codeStart≤target ∧ (bytes.drop (target-layout.codeStart+12)).take 12=
        ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_read20BufferGuardBlock built
  have labelShape : items=before ++ .label 20 ::
      (.bytes [0x88,0xd0,0x3c,0x20] :: .branch .belowOrEqual 21 ::
        .bytes [0x3b,0x3e,0xfe,0xff] :: .branch .above 2 :: .bytes [0xaa,0x96] :: .label 21 :: after) := by
    simpa [nativeRead20BufferGuardBlock,List.append_assoc] using shape
  let target := layout.codeStart+(before.map Asm.size).sum
  have found : lookupLabel labels 20=.ok target := assemble_split_label_lookup labelShape assembled
  let frontItems := before ++ [.label 20,.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21]
  have guardShape : items=frontItems ++ .bytes [0x3b,0x3e,0xfe,0xff] ::
      .branch .above 2 :: .bytes [0xaa,0x96] :: .label 21 :: after := by
    simpa [frontItems,nativeRead20BufferGuardBlock,List.append_assoc] using shape
  obtain ⟨site,error,errorFound,sitePosition,_,whole⟩ := assemble_literal_branch_prefix guardShape assembled
  have siteEq : site=target+12 := by rw [sitePosition];simp [frontItems,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have base : layout.codeStart≤target := by simp [target]
  have relative : site-layout.codeStart=target-layout.codeStart+12 := by rw [siteEq];omega
  rw [relative] at whole
  exact ⟨target,error,found,errorFound,base,by simpa [siteEq,branchOpcode,Nat.add_assoc] using whole⟩

def NativeRead20BufferGuardProvenance (image : Image) : Prop :=
  ∃ target error, lookupLabel image.labels 20 = .ok target ∧ lookupLabel image.labels 2 = .ok error ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart+12)).take 12 =
      ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)).map (BitVec.ofNat 8)
set_option maxHeartbeats 1000000 in
private theorem compileImage_read20_buffer_guard_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeRead20BufferGuardProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeRead20BufferGuardProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeRead20_buffer_guard_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled

/-- Uniform compiler buffer/store provenance, without testing sample inputs. -/
theorem fullCompile_read20_buffer_guard_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeRead20BufferGuardProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_read20_buffer_guard_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_read20BufferGuardBlock
#print axioms SlispCompiler.Correctness.assemble_nativeRead20_buffer_guard_bytes
#print axioms SlispCompiler.Correctness.fullCompile_read20_buffer_guard_bytes
