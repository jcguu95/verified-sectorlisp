import SlispCompiler.Correctness.FullImageGetTokenLookDispatch

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Actual relocated buffer guard and STOSB/XCHG block.
Aided by Muse Spark and Codex. -/
def nativeGetTokenBufferBlock : List Asm :=
  [.label 20,.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21,
    .bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2,.bytes [0xaa,0x96],.label 21]

private def nativeBeforeGetTokenBufferBlock : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174),.label 9] ++ Full.stackGuard ++ [movReg .di .cx]

private theorem resultMap_getTokenBufferBlock {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeGetTokenBufferBlock ++ nativeGetTokenBufferBlock ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeGetTokenBufferBlock ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeGetTokenBufferBlock,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_getTokenBufferBlock {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeGetTokenBufferBlock ++ nativeGetTokenBufferBlock ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenBufferBlock ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_getTokenBufferBlock built

theorem buildNativeAssemblyBody_getTokenBufferBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenBufferBlock ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_getTokenBufferBlock
  simpa [nativeBeforeGetTokenBufferBlock,nativeGetTokenBufferBlock,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_getTokenBufferBlock {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeGetTokenBufferBlock ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_getTokenBufferBlock bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩



/-- Actual buffer CMP/JA, STOSB/XCHG and keyboard label positions. -/
theorem assemble_nativeGetToken_buffer_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target error, lookupLabel labels 20 = .ok target ∧ lookupLabel labels 2 = .ok error ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart+12)).take 12 =
        ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+24)).take 2 = [0xaa,0x96].map (BitVec.ofNat 8) ∧
      lookupLabel labels 21 = .ok (target+26) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_getTokenBufferBlock built
  have labelShape : items = before ++ .label 20 ::
      (.bytes [0x88,0xd0,0x3c,0x20] :: .branch .belowOrEqual 21 ::
        .bytes [0x3b,0x3e,0xfe,0xff] :: .branch .above 2 :: .bytes [0xaa,0x96] :: .label 21 :: after) := by
    simpa [nativeGetTokenBufferBlock,List.append_assoc] using shape
  let target := layout.codeStart+(before.map Asm.size).sum
  have found : lookupLabel labels 20 = .ok target := assemble_split_label_lookup labelShape assembled
  let frontItems := before ++ [.label 20,.bytes [0x88,0xd0,0x3c,0x20],.branch .belowOrEqual 21]
  have guardShape : items = frontItems ++ .bytes [0x3b,0x3e,0xfe,0xff] ::
      .branch .above 2 :: .bytes [0xaa,0x96] :: .label 21 :: after := by
    simpa [frontItems,nativeGetTokenBufferBlock,List.append_assoc] using shape
  obtain ⟨site,error,errorFound,sitePosition,_,whole⟩ := assemble_literal_branch_prefix guardShape assembled
  have siteEq : site = target+12 := by rw [sitePosition];simp [frontItems,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  let storeItems := frontItems ++ [.bytes [0x3b,0x3e,0xfe,0xff],.branch .above 2]
  have storeShape : items = storeItems ++ .bytes [0xaa,0x96] :: .label 21 :: after := by
    simpa [storeItems,frontItems,nativeGetTokenBufferBlock,List.append_assoc] using shape
  obtain ⟨store,storePosition,_,storeWindow⟩ := assemble_unlabelled_literal_bytes storeShape assembled
  have storeEq : store = target+24 := by rw [storePosition];simp [storeItems,frontItems,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  let finishItems := storeItems ++ [.bytes [0xaa,0x96]]
  have finishShape : items = finishItems ++ .label 21 :: after := by
    simpa [finishItems,storeItems,frontItems,nativeGetTokenBufferBlock,List.append_assoc] using shape
  have finishFound := assemble_split_label_lookup finishShape assembled
  have finishPosition : layout.codeStart+(finishItems.map Asm.size).sum = target+26 := by
    simp [finishItems,storeItems,frontItems,target,Asm.size,List.map_append,List.sum_append,Nat.add_assoc]
  have base : layout.codeStart ≤ target := by simp [target]
  have guardRelative : site-layout.codeStart = target-layout.codeStart+12 := by rw [siteEq];omega
  have storeRelative : store-layout.codeStart = target-layout.codeStart+24 := by rw [storeEq];omega
  rw [guardRelative] at whole
  exact ⟨target,error,found,errorFound,base,
    by simpa [siteEq,branchOpcode,Nat.add_assoc] using whole,
    by simpa [storeRelative] using storeWindow,
    by simpa only [finishPosition] using finishFound⟩

def NativeGetTokenBufferProvenance (image : Image) : Prop :=
  ∃ target error, lookupLabel image.labels 20 = .ok target ∧ lookupLabel image.labels 2 = .ok error ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart+12)).take 12 =
      ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)).map (BitVec.ofNat 8) ∧
    (image.code.drop (target-image.layout.codeStart+24)).take 2 = [0xaa,0x96].map (BitVec.ofNat 8) ∧
    lookupLabel image.labels 21 = .ok (target+26)
set_option maxHeartbeats 1000000 in
private theorem compileImage_buffer_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeGetTokenBufferProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeGetTokenBufferProvenance]
  rintro _ _ _ _ _ _ _ _ _ _ items built ⟨code,labels⟩ assembled
    _ _ _ _ _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  simpa using assemble_nativeGetToken_buffer_bytes
    (layout := {source.layout with codeLimit := 65536}) built assembled

/-- Uniform compiler buffer/store provenance, without testing sample inputs. -/
theorem fullCompile_getToken_buffer_bytes {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeGetTokenBufferProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (compileImage_buffer_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_getTokenBufferBlock
#print axioms SlispCompiler.Correctness.assemble_nativeGetToken_buffer_bytes
#print axioms SlispCompiler.Correctness.fullCompile_getToken_buffer_bytes
