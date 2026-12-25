import SlispCompiler.Correctness.PrintNativeProvenance

/- Actual native PRINT TEST SI and complete conditional routing bytes.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def nativePrintRouteHead : List Asm := nativePrintHead ++
  [testReg .si,.branch .sign (Full.rawLabel 122),.jump (Full.rawLabel 174)]

private theorem resultMap_printRoute {run : Result (List Asm)}
    {leadItems after items : List Asm}
    (built : (fun before => before ++ leadItems ++ (nativePrintRouteHead ++ after)) <$> run=.ok items) :
    ∃ before after,items=before ++ nativePrintRouteHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ leadItems,after,by simp [List.append_assoc]⟩

private theorem resultBindMap_printRoute {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {leadItems after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++ leadItems ++ (nativePrintRouteHead ++ after)) <$> run value)=.ok items) :
    ∃ before after,items=before ++ nativePrintRouteHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_printRoute built

theorem buildNativeAssemblyBody_printRouteHead {source : Image} {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout=.ok items) :
    ∃ before after,items=before ++ nativePrintRouteHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_printRoute (leadItems:=nativeBeforePrint)
  simpa [nativeBeforePrint,nativePrintRouteHead,nativePrintHead,List.append_assoc] using built

theorem buildNativeAssembly_printRouteHead {source : Image} {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout=.ok items) :
    ∃ before after,items=before ++ nativePrintRouteHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built;contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,bodyEq⟩ := buildNativeAssemblyBody_printRouteHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by rw [bodyEq];simp [List.append_assoc]⟩

/-- The two-byte TEST SI and the complete eleven-byte branch/jump block
are emitted after the real twelve-byte native guard. -/
theorem assemble_nativePrint_route_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout=.ok items)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    ∃ target cellTarget atomTarget,
      lookupLabel labels 10=.ok target ∧
      lookupLabel labels (Full.rawLabel 122)=.ok cellTarget ∧
      lookupLabel labels (Full.rawLabel 174)=.ok atomTarget ∧
      layout.codeStart≤target ∧
      (bytes.drop ((target-layout.codeStart)+12)).take 4=[0x85,0xf6,0x78,3] ∧
      (bytes.drop ((target-layout.codeStart)+14)).take 11=
        ([0x78,3,0xe9,3,0,0xe9] ++ relativeBytes cellTarget (target+22) ++
          [0xe9] ++ relativeBytes atomTarget (target+25)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_printRouteHead built
  let afterGuard : List Asm := [testReg .si,.branch .sign (Full.rawLabel 122),.jump (Full.rawLabel 174)] ++ after
  have labelShape : items=before ++ .label 10 :: .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 :: afterGuard := by
    simpa [nativePrintRouteHead,nativePrintHead,Full.stackGuard,afterGuard,List.append_assoc] using shape
  obtain ⟨target,_,found,_,lower,targetEq,_,_⟩ := assemble_label_literal_branch_prefix labelShape assembled
  let beforeTest := before ++ nativePrintHead
  have testShape : items=beforeTest ++ .bytes [0x85,0xf6] :: .branch .sign (Full.rawLabel 122) :: .jump (Full.rawLabel 174) :: after := by
    simpa [beforeTest,nativePrintRouteHead,testReg,registerCode,List.append_assoc] using shape
  obtain ⟨testSite,cellTarget,cellFound,testSiteEq,test4,_⟩ := assemble_literal_branch_prefix testShape assembled
  have testSiteValue : testSite=target+12 := by
    rw [testSiteEq,targetEq]
    simp [beforeTest,nativePrintHead,Full.stackGuard,Asm.size]
    omega
  have testDrop : testSite-layout.codeStart=(target-layout.codeStart)+12 := by omega
  rw [testDrop] at test4
  let beforeBranch := beforeTest ++ [testReg .si]
  have branchShape : items=beforeBranch ++ .branch .sign (Full.rawLabel 122) :: .jump (Full.rawLabel 174) :: after := by
    simpa [beforeBranch,beforeTest,nativePrintRouteHead,List.append_assoc] using shape
  obtain ⟨cellTarget',atomTarget,cellFound',atomFound,route11⟩ := assemble_branch_jump_bytes branchShape assembled
  have sameCell : cellTarget'=cellTarget := by rw [cellFound] at cellFound';exact (Except.ok.inj cellFound').symm
  subst cellTarget'
  have branchSize : (beforeBranch.map Asm.size).sum=(target-layout.codeStart)+14 := by
    rw [targetEq]
    simp [beforeBranch,beforeTest,nativePrintHead,Full.stackGuard,Asm.size,testReg,registerCode]
  have branchAddress : layout.codeStart+(beforeBranch.map Asm.size).sum=target+14 := by rw [branchSize];omega
  rw [branchAddress,branchSize] at route11
  exact ⟨target,cellTarget,atomTarget,found,cellFound,atomFound,lower,
    by simpa [branchOpcode] using test4,by simpa [branchOpcode,Nat.add_assoc] using route11⟩

def NativePrintRouteCodeProvenance (image : Image) : Prop :=
  ∃ target cellTarget atomTarget,
    lookupLabel image.labels 10=.ok target ∧
    lookupLabel image.labels (Full.rawLabel 122)=.ok cellTarget ∧
    lookupLabel image.labels (Full.rawLabel 174)=.ok atomTarget ∧
    image.layout.codeStart≤target ∧
    (image.code.drop ((target-image.layout.codeStart)+12)).take 4=[0x85,0xf6,0x78,3] ∧
    (image.code.drop ((target-image.layout.codeStart)+14)).take 11=
      ([0x78,3,0xe9,3,0,0xe9] ++ relativeBytes cellTarget (target+22) ++
        [0xe9] ++ relativeBytes atomTarget (target+25)).map (BitVec.ofNat 8)

theorem compileImage_nativePrintRouteCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativePrintRouteCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativePrintRouteCodeProvenance]
  grind (gen:=30) (splits:=30) (ematch:=20) only [→ assemble_nativePrint_route_bytes]

theorem fullCompile_nativePrintRouteCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : NativePrintRouteCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled;contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok (compileImage_nativePrintRouteCode_satisfies source) compiled

theorem assemble_print_rawTargets {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset)))=.ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 122)=.ok 122 ∧
      lookupLabel labels (Full.rawLabel 174)=.ok 174 := by
  exact ⟨assemble_external_lookup rfl assembled,assemble_external_lookup rfl assembled⟩

theorem compileImage_print_rawTargets_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      lookupLabel image.labels (Full.rawLabel 122)=.ok 122 ∧
      lookupLabel image.labels (Full.rawLabel 174)=.ok 174) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen:=30) (splits:=30) (ematch:=20) only [→ assemble_print_rawTargets]

theorem fullCompile_print_rawTargets {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    lookupLabel image.labels (Full.rawLabel 122)=.ok 122 ∧
      lookupLabel image.labels (Full.rawLabel 174)=.ok 174 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled;contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok (post:=fun image =>
      lookupLabel image.labels (Full.rawLabel 122)=.ok 122 ∧
      lookupLabel image.labels (Full.rawLabel 174)=.ok 174)
      (compileImage_print_rawTargets_satisfies source) compiled

theorem fullCompile_nativePrintFixedRouteCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ target,lookupLabel image.labels 10=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop ((target-image.layout.codeStart)+12)).take 4=[0x85,0xf6,0x78,3] ∧
      (image.code.drop ((target-image.layout.codeStart)+14)).take 11=
        ([0x78,3,0xe9,3,0,0xe9] ++ relativeBytes 122 (target+22) ++
          [0xe9] ++ relativeBytes 174 (target+25)).map (BitVec.ofNat 8) := by
  obtain ⟨target,cellTarget,atomTarget,found,cellFound,atomFound,lower,test,route⟩ := fullCompile_nativePrintRouteCode compiled
  obtain ⟨cellFixed,atomFixed⟩ := fullCompile_print_rawTargets compiled
  rw [cellFixed] at cellFound
  rw [atomFixed] at atomFound
  have cellEq : cellTarget=122 := (Except.ok.inj cellFound).symm
  have atomEq : atomTarget=174 := (Except.ok.inj atomFound).symm
  subst cellTarget
  subst atomTarget
  exact ⟨target,found,lower,test,route⟩

end SlispCompiler.Correctness
