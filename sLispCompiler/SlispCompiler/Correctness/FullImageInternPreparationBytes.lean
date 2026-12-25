import SlispCompiler.Correctness.FullImageInternGuardBytes
import SlispCompiler.Correctness.FullImageGetTokenInitializationBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
/- Actual native Intern preparation bytes; aided by Muse Spark and Codex. -/
/-- The fixed prefix emitted for READ's native GetToken procedure. -/
def nativeInternPreparationBody : List Asm :=
  [pushReg .cx,movReg .bp .di,aluReg .sub .bp .cx,.bytes [0x45,0x31,0xff]]
def nativeInternPreparationHead : List Asm := [.label 12] ++ Full.stackGuard ++
  nativeInternPreparationBody ++ [.label 30]
private def nativeBeforeInternPreparationHead : List Asm :=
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

private theorem resultMap_internPreparationHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeInternPreparationHead ++ nativeInternPreparationHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeInternPreparationHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeInternPreparationHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_internPreparationHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeInternPreparationHead ++ nativeInternPreparationHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeInternPreparationHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_internPreparationHead built

theorem buildNativeAssemblyBody_internPreparationHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternPreparationHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_internPreparationHead
  simpa [nativeBeforeInternPreparationHead,nativeInternPreparationHead,nativeInternPreparationBody,nativeGetTokenHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_internPreparationHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeInternPreparationHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_internPreparationHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

theorem assemble_nativeIntern_preparation_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target, lookupLabel labels 12=.ok target ∧ layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart+12)).take 1=[0x51].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+13)).take 2=[0x89,0xfd].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+15)).take 2=[0x29,0xcd].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart+17)).take 3=[0x45,0x31,0xff].map (BitVec.ofNat 8) ∧
      lookupLabel labels 30=.ok (target+20) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_internPreparationHead built
  let target := layout.codeStart+(before.map Asm.size).sum
  let front := before++[.label 12]++Full.stackGuard
  have labelShape : items=before++ .label 12 :: (Full.stackGuard++nativeInternPreparationBody++[.label 30]++after) := by
    simpa [nativeInternPreparationHead,List.append_assoc] using shape
  have found := assemble_split_label_lookup labelShape assembled
  have shape0 : items=(front)++ .bytes [0x51] :: ([movReg .bp .di,aluReg .sub .bp .cx,.bytes [0x45,0x31,0xff],.label 30]++after) := by
    simpa [front,nativeInternPreparationHead,nativeInternPreparationBody,pushReg,movReg,aluReg,registerCode,List.append_assoc] using shape
  obtain ⟨site0,position0,_,window0⟩ := assemble_unlabelled_literal_bytes shape0 assembled
  have site0Eq : site0=target+12 := by
    rw [position0]
    simp [target,front,Full.stackGuard,Asm.size,Nat.add_assoc]
  have relative0 : site0-layout.codeStart=target-layout.codeStart+12 := by
    rw [site0Eq];dsimp [target];omega
  have shape1 : items=(front++[pushReg .cx])++ .bytes [0x89,0xfd] :: ([aluReg .sub .bp .cx,.bytes [0x45,0x31,0xff],.label 30]++after) := by
    simpa [front,nativeInternPreparationHead,nativeInternPreparationBody,pushReg,movReg,aluReg,registerCode,List.append_assoc] using shape
  obtain ⟨site1,position1,_,window1⟩ := assemble_unlabelled_literal_bytes shape1 assembled
  have site1Eq : site1=target+13 := by
    rw [position1]
    simp [target,front,Full.stackGuard,Asm.size,pushReg,registerCode,Nat.add_assoc]
  have relative1 : site1-layout.codeStart=target-layout.codeStart+13 := by
    rw [site1Eq];dsimp [target];omega
  have shape2 : items=(front++[pushReg .cx,movReg .bp .di])++ .bytes [0x29,0xcd] :: ([.bytes [0x45,0x31,0xff],.label 30]++after) := by
    simpa [front,nativeInternPreparationHead,nativeInternPreparationBody,pushReg,movReg,aluReg,registerCode,List.append_assoc] using shape
  obtain ⟨site2,position2,_,window2⟩ := assemble_unlabelled_literal_bytes shape2 assembled
  have site2Eq : site2=target+15 := by
    rw [position2]
    simp [target,front,Full.stackGuard,Asm.size,pushReg,movReg,registerCode,Nat.add_assoc]
  have relative2 : site2-layout.codeStart=target-layout.codeStart+15 := by
    rw [site2Eq];dsimp [target];omega
  have shape3 : items=(front++[pushReg .cx,movReg .bp .di,aluReg .sub .bp .cx])++ .bytes [0x45,0x31,0xff] :: ([.label 30]++after) := by
    simpa [front,nativeInternPreparationHead,nativeInternPreparationBody,pushReg,movReg,aluReg,registerCode,List.append_assoc] using shape
  obtain ⟨site3,position3,_,window3⟩ := assemble_unlabelled_literal_bytes shape3 assembled
  have site3Eq : site3=target+17 := by
    rw [position3]
    simp [target,front,Full.stackGuard,Asm.size,pushReg,movReg,aluReg,registerCode,Nat.add_assoc]
  have relative3 : site3-layout.codeStart=target-layout.codeStart+17 := by
    rw [site3Eq];dsimp [target];omega
  have nextShape : items=(front++nativeInternPreparationBody)++ .label 30 :: after := by
    simpa [front,nativeInternPreparationHead,List.append_assoc] using shape
  have nextFound := assemble_split_label_lookup nextShape assembled
  have nextPosition : layout.codeStart+((front++nativeInternPreparationBody).map Asm.size).sum=target+20 := by
    simp [target,front,nativeInternPreparationBody,Full.stackGuard,Asm.size,pushReg,movReg,aluReg,registerCode,Nat.add_assoc]
  exact ⟨target,found,by simp [target],by simpa [relative0] using window0,
    by simpa [relative1] using window1,by simpa [relative2] using window2,
    by simpa [relative3] using window3,by simpa only [nextPosition] using nextFound⟩

def NativeInternPreparationProvenance (image : Image) : Prop :=
    ∃ target, lookupLabel image.labels 12=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart+12)).take 1=[0x51].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+13)).take 2=[0x89,0xfd].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+15)).take 2=[0x29,0xcd].map (BitVec.ofNat 8) ∧
      (image.code.drop (target-image.layout.codeStart+17)).take 3=[0x45,0x31,0xff].map (BitVec.ofNat 8) ∧
      lookupLabel image.labels 30=.ok (target+20)

theorem compileImage_nativeInternPreparation_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeInternPreparationProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeInternPreparationProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativeIntern_preparation_bytes]

theorem fullCompile_nativeInternPreparationCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativeInternPreparationProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativeInternPreparation_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_internPreparationHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_internPreparationHead
#print axioms SlispCompiler.Correctness.assemble_nativeIntern_preparation_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeInternPreparationCode
