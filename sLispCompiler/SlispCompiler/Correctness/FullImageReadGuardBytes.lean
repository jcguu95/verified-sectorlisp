import SlispCompiler.Correctness.FullImageGetTokenNative9
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeReadHead : List Asm := [.label 8] ++ Full.stackGuard
private def nativeBeforeReadHead : List Asm :=
  nativeConsHeapRouteHead ++ [.label 7] ++ Full.stackGuard ++
    [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),.jump (Full.rawLabel 308)]

private theorem resultMap_readHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeReadHead ++ nativeReadHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeReadHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeReadHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_readHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeReadHead ++ nativeReadHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeReadHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_readHead built

theorem buildNativeAssemblyBody_readHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeReadHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_readHead
  simpa [nativeBeforeReadHead,nativeReadHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_readHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeReadHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_readHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeRead_guard_normal_bytes {source : Image}
    {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 8 = .ok target ∧ layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_readHead built
  have labelShape : items = before ++ .label 8 :: .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 :: after := by
    simpa [nativeReadHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,_,base,_,_,twelve⟩ := assemble_label_literal_branch_prefix labelShape assembled
  have nine := congrArg (List.take 9) twelve
  exact ⟨target,found,base,by simpa [branchOpcode,List.take_take] using nine⟩

def NativeReadGuardNormalCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 8 = .ok target ∧ image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)

theorem compileImage_nativeReadGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeReadGuardNormalCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeReadGuardNormalCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeRead_guard_normal_bytes]

theorem fullCompile_nativeReadGuardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) : NativeReadGuardNormalCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativeReadGuardCode_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_readHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_readHead
#print axioms SlispCompiler.Correctness.assemble_nativeRead_guard_normal_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeReadGuardCode
