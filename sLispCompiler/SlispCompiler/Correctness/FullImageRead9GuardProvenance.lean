import SlispCompiler.Correctness.ConsNativeProvenance

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86 AssemblyConcrete

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The fixed prefix emitted for READ's native Read9Stack procedure. -/
def nativeRead9StackHead : List Asm :=
  [.label 9] ++ Full.stackGuard ++ [movReg .di .cx,.label 20]

private def nativeBeforeRead9StackHead : List Asm :=
  nativeConsHeapRouteHead ++
    [.label 7] ++ Full.stackGuard ++
      [aluReg .cmp .di .dx,.branch .below (Full.rawLabel 249),
        .jump (Full.rawLabel 308),.label 8] ++ Full.stackGuard ++
      [.call 9,.jump (Full.rawLabel 291),.label 10] ++ Full.stackGuard ++
      [testReg .si,.branch .sign (Full.rawLabel 122),
        .jump (Full.rawLabel 174)]

private theorem resultMap_read9StackHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++
      (nativeBeforeRead9StackHead ++ nativeRead9StackHead ++ after)) <$> run =
        .ok items) :
    ∃ before after, items = before ++ nativeRead9StackHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before ++ nativeBeforeRead9StackHead,after,by
      simp [List.append_assoc]⟩

private theorem resultBindMap_read9StackHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++
        (nativeBeforeRead9StackHead ++ nativeRead9StackHead ++ after)) <$>
          run value) = .ok items) :
    ∃ before after, items = before ++ nativeRead9StackHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_read9StackHead built

private theorem buildNativeAssemblyBody_read9StackHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead9StackHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_read9StackHead
  simpa [nativeBeforeRead9StackHead,nativeRead9StackHead,nativeConsHeapRouteHead,
    nativeConsHead,List.append_assoc] using built

private theorem buildNativeAssembly_read9StackHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeRead9StackHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,shape⟩ :=
      buildNativeAssemblyBody_read9StackHead bodyResult
    exact ⟨Full.nativeEntryAssembly source ++ before,after,by
      rw [shape]
      simp [List.append_assoc]⟩

/-- Successful assembly resolves label 9 and emits the actual stack-guard
prefix there.  The six-byte view includes the decoded CMP and JB opcodes; the
twelve-byte view additionally certifies the assembler's branch trampoline. -/
private theorem assemble_nativeRead9Stack_label9_guard_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target stackError,
      lookupLabel labels 9 = .ok target ∧
      lookupLabel labels 3 = .ok stackError ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 6 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take 12 =
        ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes stackError (target+12)).map (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_read9StackHead built
  have labelShape : items = before ++ .label 9 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 ::
      ([movReg .di .cx,.label 20] ++ after) := by
    simpa [nativeRead9StackHead,Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,stackError,found,errorFound,bound,_position,six,twelve⟩ :=
    assemble_label_literal_branch_prefix labelShape assembled
  exact ⟨target,stackError,found,errorFound,bound,by
    simpa [branchOpcode] using six,by
    simpa [branchOpcode] using twelve⟩

def NativeRead9StackGuardCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 9 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 6 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8)

set_option maxHeartbeats 1000000 in
private theorem compileImage_nativeRead9StackGuardCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeRead9StackGuardCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeRead9StackGuardCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeRead9Stack_label9_guard_bytes]

private theorem fullCompile_nativeRead9StackGuardCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeRead9StackGuardCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeRead9StackGuardCode_satisfies source) compiled

/-- The successful arm only needs the first nine bytes: CMP, JB, and the
    assembler-generated E9 +3 trampoline. -/
def NativeRead9StackGuardNormalCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 9 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
        (BitVec.ofNat 8)

private theorem assemble_nativeRead9Stack_label9_guard_normal_bytes {source : Image}
    {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 9 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 9 =
        [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
          (BitVec.ofNat 8) := by
  obtain ⟨target,stackError,found,_errorFound,bound,_six,twelve⟩ :=
    assemble_nativeRead9Stack_label9_guard_bytes built assembled
  refine ⟨target,found,bound,?_⟩
  have selected := congrArg (List.take 9) twelve
  simpa [List.take_take] using selected

set_option maxHeartbeats 1000000 in
private theorem compileImage_nativeRead9StackGuardNormalCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeRead9StackGuardNormalCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeRead9StackGuardNormalCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeRead9Stack_label9_guard_normal_bytes]

private theorem fullCompile_nativeRead9StackGuardNormalCode {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    NativeRead9StackGuardNormalCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>=
    Full.compileImage) = .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeRead9StackGuardNormalCode_satisfies source) compiled

theorem fullCompile_nativeRead9GuardBranchCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ target,lookupLabel image.labels 9=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop (target-image.layout.codeStart)).take 6=[0x3b,0x26,0xfc,0xff,0x72,0x03] := by
  obtain ⟨target,found,base,nine⟩ := fullCompile_nativeRead9StackGuardNormalCode compiled
  refine ⟨target,found,base,?_⟩
  simpa [List.take_take] using congrArg (List.take 6) nine

theorem fullCompile_nativeRead9GuardSkipCode {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ target,lookupLabel image.labels 9=.ok target ∧ image.layout.codeStart≤target ∧
      (image.code.drop ((target-image.layout.codeStart)+6)).take 3=[0xe9,3,0] := by
  obtain ⟨target,found,base,nine⟩ := fullCompile_nativeRead9StackGuardNormalCode compiled
  refine ⟨target,found,base,?_⟩
  simpa [List.drop_take,List.take_take,List.drop_drop] using congrArg (fun bytes : List Byte => (bytes.drop 6).take 3) nine
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_nativeRead9GuardBranchCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeRead9GuardSkipCode
