import SlispCompiler.Correctness.ConsNativeProvenance

/- Actual native PRINT guard provenance from the compiler and assembler.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def nativePrintHead : List Asm := [.label 10] ++ Full.stackGuard

def nativeBeforePrint : List Asm :=
  [.label 6] ++ Full.stackGuard ++
    [.bytes [0x3b,0x0e,0xfe,0xff],.branch .above 2,
     .bytes [0x87,0xf9,0x89,0x0d,0x89,0x01],.jump (Full.rawLabel 246),
     .label 7] ++ Full.stackGuard ++
    [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),.jump (Full.rawLabel 308),
     .label 8] ++ Full.stackGuard ++ [.call 9,.jump (Full.rawLabel 291)]

private theorem resultMap_printHead {run : Result (List Asm)}
    {leadItems after items : List Asm}
    (built : (fun before => before ++ leadItems ++ (nativePrintHead ++ after)) <$> run = .ok items) :
    ∃ before after,items=before ++ nativePrintHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ leadItems,after,by simp [List.append_assoc]⟩

private theorem resultBindMap_printHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {leadItems after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++ leadItems ++ (nativePrintHead ++ after)) <$> run value)=.ok items) :
    ∃ before after,items=before ++ nativePrintHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_printHead built

theorem buildNativeAssemblyBody_printHead {source : Image} {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout=.ok items) :
    ∃ before after,items=before ++ nativePrintHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_printHead (leadItems := nativeBeforePrint)
  simpa [nativeBeforePrint,nativePrintHead,List.append_assoc] using built

theorem buildNativeAssembly_printHead {source : Image} {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout=.ok items) :
    ∃ before after,items=before ++ nativePrintHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built;contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,bodyEq⟩ := buildNativeAssemblyBody_printHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by rw [bodyEq];simp [List.append_assoc]⟩

/-- Successful assembly supplies label10, the stack-error label3 and the exact
CMP/JC/skip/stack-error displacement bytes. -/
theorem assemble_nativePrint_label10_guard_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target stackError,
      lookupLabel labels 10=.ok target ∧ lookupLabel labels 3=.ok stackError ∧
      layout.codeStart≤target ∧
      (bytes.drop (target-layout.codeStart)).take 6=[0x3b,0x26,0xfc,0xff,0x72,0x03] ∧
      (bytes.drop (target-layout.codeStart)).take 12=
        ([0x3b,0x26,0xfc,0xff,0x72,3,0xe9,3,0,0xe9] ++ relativeBytes stackError (target+12)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_printHead built
  have itemsEq : items=before ++ .label 10 :: .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 :: after := by
    simpa [nativePrintHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,errorFound,lower,_,bytes6,bytes12⟩ := assemble_label_literal_branch_prefix itemsEq assembled
  exact ⟨target,stackError,found,errorFound,lower,by simpa [branchOpcode] using bytes6,
    by simpa [branchOpcode] using bytes12⟩

def NativePrintGuardCodeProvenance (image : Image) : Prop :=
  ∃ target stackError,lookupLabel image.labels 10=.ok target ∧ lookupLabel image.labels 3=.ok stackError ∧
    image.layout.codeStart≤target ∧
    (image.code.drop (target-image.layout.codeStart)).take 6=[0x3b,0x26,0xfc,0xff,0x72,0x03] ∧
    (image.code.drop (target-image.layout.codeStart)).take 12=
      ([0x3b,0x26,0xfc,0xff,0x72,3,0xe9,3,0,0xe9] ++ relativeBytes stackError (target+12)).map (BitVec.ofNat 8)

theorem compileImage_nativePrintGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativePrintGuardCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativePrintGuardCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_nativePrint_label10_guard_bytes]

theorem fullCompile_nativePrintGuardCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativePrintGuardCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled;contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativePrintGuardCode_satisfies source) compiled

/-- The exact twelve-byte compiler guard contains the real skip instruction. -/
theorem fullCompile_nativePrintGuardSkipCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ target,lookupLabel image.labels 10=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop ((target-image.layout.codeStart)+6)).take 3=[0xe9,3,0] := by
  obtain ⟨target,stackError,found,errorFound,lower,six,twelve⟩ := fullCompile_nativePrintGuardCode compiled
  refine ⟨target,found,lower,?_⟩
  have selected := congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) twelve
  simp only [List.drop_take,List.drop_drop,List.take_take] at selected
  simpa [relativeBytes,wordBytes] using selected


theorem fullCompile_nativePrintGuardBranchCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ target,lookupLabel image.labels 10=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart)).take 6=[0x3b,0x26,0xfc,0xff,0x72,0x03] := by
  obtain ⟨target,stackError,found,errorFound,lower,six,twelve⟩ := fullCompile_nativePrintGuardCode compiled
  exact ⟨target,found,lower,six⟩

/-- The shared stack-CMP loaded-byte predicate has no label6 assumption. -/
theorem nativePrintGuardLoaded_of_code {image : Image} {machine : State} {target : Nat}
    (baseBound : image.layout.codeStart≤target)
    (guard : (image.code.drop (target-image.layout.codeStart)).take 4=[0x3b,0x26,0xfc,0xff])
    (loaded : CodeBytesLoaded image machine) : NativeConsGuardLoaded image machine target := by
  intro i byte selected
  have inside : i<4 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa using this
  have selectedCode := congrArg (fun bytes : List Byte => bytes[i]?) guard
  simp only [List.getElem?_take,inside,ite_true,List.getElem?_drop,selected] at selectedCode
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte (selectedCode.trans selected)
  have address : image.layout.codeStart+((target-image.layout.codeStart)+i)=target+i := by omega
  simpa only [address] using memoryByte

end SlispCompiler.Correctness
