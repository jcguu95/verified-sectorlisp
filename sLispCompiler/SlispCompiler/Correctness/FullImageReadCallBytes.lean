import SlispCompiler.Correctness.FullImageReadGuardBytes
import SlispCompiler.Correctness.FullImageAssemblerEncodedWindow
import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeReadCallHead : List Asm := [.label 8] ++ Full.stackGuard ++
  [.call 9,.jump (Full.rawLabel 291)]
private def nativeBeforeReadCallHead : List Asm :=
  nativeConsHeapRouteHead ++ [.label 7] ++ Full.stackGuard ++
    [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),.jump (Full.rawLabel 308)]

private theorem resultMap_readCallHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeReadCallHead ++ nativeReadCallHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeReadCallHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeReadCallHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_readCallHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeReadCallHead ++ nativeReadCallHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeReadCallHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_readCallHead built

theorem buildNativeAssemblyBody_readCallHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeReadCallHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_readCallHead
  simpa [nativeBeforeReadCallHead,nativeReadCallHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_readCallHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeReadCallHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_readCallHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

/-- The actual native READ body calls resolved label9 after its twelve-byte
stack guard. Its saved return address is label8+15, not raw185. -/
theorem assemble_nativeRead_call_bytes {source : Image}
    {layout : Layout} {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target callee, lookupLabel labels 8 = .ok target ∧
      lookupLabel labels 9 = .ok callee ∧ layout.codeStart ≤ target ∧
      (bytes.drop (target+12-layout.codeStart)).take 3 =
        ([0xe8] ++ relativeBytes callee (target+15)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_readCallHead built
  let target := layout.codeStart+(before.map Asm.size).sum
  have labelShape : items=before++ .label 8 :: (Full.stackGuard++[.call 9,.jump (Full.rawLabel 291)]++after) := by
    simpa [nativeReadCallHead,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  obtain ⟨callee,_,calleeFound,_,_,_,_⟩ := assemble_nativeGetToken_label9_guard_bytes built assembled
  have callShape : items=(before++nativeReadHead)++ .call 9 :: (.jump (Full.rawLabel 291)::after) := by
    simpa [nativeReadCallHead,nativeReadHead,List.append_assoc] using shape
  have prefixSize : ((before++nativeReadHead).map Asm.size).sum=(before.map Asm.size).sum+12 := by
    simp [nativeReadHead,Full.stackGuard,Asm.size]
  have encoded : encodeAsm labels (layout.codeStart+((before++nativeReadHead).map Asm.size).sum) (.call 9)=
      .ok ([0xe8]++relativeBytes callee (target+15)) := by
    rw [prefixSize]
    simp [encodeAsm,calleeFound,target,Nat.add_assoc]
  have window := assemble_encoded_occurrence_bytes callShape encoded assembled
  refine ⟨target,callee,found,calleeFound,by simp [target],?_⟩
  simpa [target,nativeReadHead,Full.stackGuard,Asm.size,relativeBytes,wordBytes,Nat.add_assoc] using window

def NativeReadCallCodeProvenance (image : Image) : Prop :=
  ∃ target callee, lookupLabel image.labels 8=.ok target ∧
    lookupLabel image.labels 9=.ok callee ∧ image.layout.codeStart≤target ∧
    (image.code.drop (target+12-image.layout.codeStart)).take 3=
      ([0xe8]++relativeBytes callee (target+15)).map (BitVec.ofNat 8)

theorem compileImage_nativeReadCallCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeReadCallCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeReadCallCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeRead_call_bytes]

theorem fullCompile_nativeReadCallCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeReadCallCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativeReadCallCode_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssembly_readCallHead
#print axioms SlispCompiler.Correctness.assemble_nativeRead_call_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeReadCallCode
