import SlispCompiler.Correctness.FullImageGetTokenNative9
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeInternHead : List Asm := [.label 12] ++ Full.stackGuard
private def nativeBeforeInternHead : List Asm :=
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

private theorem resultMap_internHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeInternHead ++ nativeInternHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeInternHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeInternHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_internHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeInternHead ++ nativeInternHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeInternHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_internHead built

theorem buildNativeAssemblyBody_internHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_internHead
  simpa [nativeBeforeInternHead,nativeInternHead,nativeGetTokenHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_internHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_internHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeIntern_guard_normal_bytes {source : Image}
    {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 12 = .ok target ∧ layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internHead built
  have labelShape : items = before ++ .label 12 :: .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 :: after := by
    simpa [nativeInternHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,_,base,_,_,twelve⟩ := assemble_label_literal_branch_prefix labelShape assembled
  have nine := congrArg (List.take 9) twelve
  exact ⟨target,found,base,by simpa [branchOpcode,List.take_take] using nine⟩

def NativeInternGuardNormalCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 12 = .ok target ∧ image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)

theorem compileImage_nativeInternGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternGuardNormalCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternGuardNormalCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeIntern_guard_normal_bytes]

theorem fullCompile_nativeInternGuardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeInternGuardNormalCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativeInternGuardCode_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_internHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_internHead
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_guard_normal_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternGuardCode
