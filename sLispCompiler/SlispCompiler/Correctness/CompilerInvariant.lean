import SlispCompiler.Correctness.AssemblerBounds
import SlispCompiler.Correctness.LoaderMemory

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-- A partial computation satisfies `post` whenever it succeeds. -/
def ResultSatisfies (result : Except error value) (post : value → Prop) : Prop :=
  match result with
  | .error _ => True
  | .ok value => post value

@[simp] theorem resultSatisfies_error {error value : Type}
    (failure : error) (post : value → Prop) :
    ResultSatisfies (.error failure) post := trivial

@[simp] theorem resultSatisfies_throw {error value : Type}
    (failure : error) (post : value → Prop) :
    ResultSatisfies (throw failure : Except error value) post := trivial

@[simp] theorem resultSatisfies_ok {error α : Type} (value : α) (post : α → Prop) :
    ResultSatisfies (.ok value : Except error α) post ↔ post value := Iff.rfl

@[simp] theorem resultSatisfies_pure {error α : Type} (value : α) (post : α → Prop) :
    ResultSatisfies (pure value : Except error α) post ↔ post value := Iff.rfl

@[simp] theorem resultSatisfies_true {error value : Type}
    (result : Except error value) :
    ResultSatisfies result (fun _ => True) := by
  cases result <;> trivial

@[simp] theorem resultSatisfies_bind {error α β : Type} (result : Except error α)
    (next : α → Except error β) (post : β → Prop) :
    ResultSatisfies (result >>= next) post ↔
      ResultSatisfies result (fun value => ResultSatisfies (next value) post) := by
  cases result <;> rfl

@[simp] theorem resultSatisfies_map {error α β : Type} (transform : α → β)
    (result : Except error α) (post : β → Prop) :
    ResultSatisfies (transform <$> result) post ↔
      ResultSatisfies result (fun value => post (transform value)) := by
  cases result <;> rfl

@[simp] theorem resultSatisfies_ite {error value : Type} (condition : Prop)
    [Decidable condition] (yes no : Except error value) (post : value → Prop) :
    ResultSatisfies (if condition then yes else no) post ↔
      (condition → ResultSatisfies yes post) ∧
      (¬condition → ResultSatisfies no post) := by
  by_cases holds : condition <;> simp [holds]

theorem resultSatisfies_of_eq_ok {error value : Type}
    {result : Except error value} {output : value}
    {post : value → Prop} (satisfies : ResultSatisfies result post)
    (success : result = .ok output) : post output := by
  rw [success] at satisfies
  exact satisfies

theorem resultSatisfies_iff {error value : Type}
    (result : Except error value) (post : value → Prop) :
    ResultSatisfies result post ↔
      ∀ output, result = .ok output → post output := by
  cases result <;> simp [ResultSatisfies]

/-- The source compiler returns the exact layout supplied by its caller. -/
theorem compile_layout_satisfies (program : Program) (layout : Layout) :
    ResultSatisfies (SlispCompiler.compile program layout)
      (fun image => image.layout = layout) := by
  simp only [SlispCompiler.compile,resultSatisfies_bind,resultSatisfies_pure,
    resultSatisfies_true,resultSatisfies_ite,implies_true,and_true]

theorem compile_layout {program : Program} {layout : Layout} {image : Image}
    (compiled : SlispCompiler.compile program layout = .ok image) :
    image.layout = layout := by
  exact resultSatisfies_of_eq_ok
    (result := SlispCompiler.compile program layout) (output := image)
    (post := fun output => output.layout = layout)
    (compile_layout_satisfies program layout) compiled

/-- In particular, the default source compiler preserves its boot data segment. -/
theorem compile_default_segment {program : Program} {image : Image}
    (compiled : SlispCompiler.compile program = .ok image) :
    image.layout.segment = 0x7c0 := by
  rw [compile_layout compiled]

/-- Fields fixed by the full-image constructor, independent of generated
    labels and patched byte values. -/
def CompileImageShape (source image : Image) : Prop :=
  image.layout = {source.layout with codeLimit := 65536} ∧
  image.codeSegment = 0x2000 ∧
  image.fullAssembly = true ∧
  image.entry = source.layout.codeStart ∧
  image.initialHeap = source.initialHeap ∧
  image.initialEnvironment = source.initialEnvironment ∧
  image.sourceRoot = source.sourceRoot ∧
  image.symbols = source.symbols

theorem compileImage_shape_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (CompileImageShape source) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure,
    resultSatisfies_true,resultSatisfies_ite,implies_true,and_true,
    CompileImageShape]

theorem compileImage_shape {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    CompileImageShape source image := by
  exact resultSatisfies_of_eq_ok
    (result := Full.compileImage source) (output := image)
    (post := CompileImageShape source)
    (compileImage_shape_satisfies source) compiled

/-- The source-dependent assembly builder can only append after the fixed
    entry block; it cannot replace or precede it. -/
theorem buildNativeAssembly_prefix {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ body, items = Full.nativeEntryAssembly source ++ body := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure =>
    rw [bodyResult] at built
    contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemEq
    exact ⟨body,itemEq.symm⟩

/-- Concrete entry contract exported by every successful full image. -/
def CompileImageNativeEntry (image : Image) : Prop :=
  image.entry = image.layout.codeStart ∧
  image.code.take (Full.nativeEntryBytes image).length =
    Full.nativeEntryBytes image

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeEntry_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      CompileImageNativeEntry := by
  simp only [Full.compileImage, Full.validateNativeEntry,
    resultSatisfies_bind, resultSatisfies_pure, resultSatisfies_ite,
    CompileImageNativeEntry]
  simp_all [Full.nativeEntryBytes]

theorem compileImage_nativeEntry {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    CompileImageNativeEntry image :=
  resultSatisfies_of_eq_ok (compileImage_nativeEntry_satisfies source) compiled

theorem compileWithSymbols_nativeEntry {text : String} {initial : SymbolTable}
    {image : Image}
    (compiled : Full.compileWithSymbols text initial = .ok image) :
    CompileImageNativeEntry image := by
  change (Full.prepareWithSymbols text initial >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text initial with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_nativeEntry compiled

theorem fullCompile_nativeEntry {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    CompileImageNativeEntry image :=
  compileWithSymbols_nativeEntry compiled

/-- The compiler's exact prefix certificate turns the loader's general native
    byte invariant into bytes addressable from the actual initial IP. -/
theorem nativeEntryBytesLoaded_of_code {image : Image} {machine : State}
    (contract : CompileImageNativeEntry image)
    (loaded : CodeBytesLoaded image machine) :
    NativeEntryBytesLoaded image machine := by
  intro i byte selected
  rcases List.getElem?_eq_some_iff.1 selected with ⟨bound,value⟩
  have prefixAt := congrArg (fun bytes : List Byte => bytes[i]?) contract.2
  rw [List.getElem?_take, if_pos bound, selected] at prefixAt
  rw [contract.1]
  exact loaded i byte prefixAt

theorem fullCompile_nativeEntryLoaded {text : String} {image : Image}
    {machine : State} (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine) :
    NativeEntryBytesLoaded image machine :=
  nativeEntryBytesLoaded_of_code (fullCompile_nativeEntry compiled) loaded

def CompileImageCodeBound (image : Image) : Prop :=
  image.layout.codeStart + image.code.length ≤ image.layout.codeLimit

theorem assemble_satisfies_code_bound (layout : Layout) (items : List Asm)
    (external : List (Nat × Nat)) :
    ResultSatisfies (assemble layout items external)
      (fun result => layout.codeStart + result.1.length ≤ layout.codeLimit) := by
  cases assembled : assemble layout items external with
  | error failure => trivial
  | ok result => exact assemble_code_bound assembled

theorem assemble_result_code_bound {layout : Layout} {items : List Asm}
    {external : List (Nat × Nat)} {result : List Byte × List (Nat × Nat)}
    (assembled : assemble layout items external = .ok result) :
    layout.codeStart + result.1.length ≤ layout.codeLimit := by
  rcases result with ⟨bytes, labels⟩
  exact assemble_code_bound assembled

theorem assemble_resultSatisfies_iff (layout : Layout) (items : List Asm)
    (external : List (Nat × Nat))
    (post : List Byte × List (Nat × Nat) → Prop) :
    ResultSatisfies (assemble layout items external) post ↔
      ∀ result, assemble layout items external = .ok result → post result :=
  resultSatisfies_iff _ _

theorem assemble_explicit_full_result_code_bound {source : Image}
    {items : List Asm} {external : List (Nat × Nat)}
    {result : List Byte × List (Nat × Nat)}
    (assembled : assemble {
      segment := source.layout.segment
      codeStart := source.layout.codeStart
      codeLimit := 65536
      stackBottom := source.layout.stackBottom
      stackTop := source.layout.stackTop
      heapStart := source.layout.heapStart
      heapLimit := source.layout.heapLimit
      symbolLimit := source.layout.symbolLimit
    } items external = .ok result) :
    source.layout.codeStart + result.1.length ≤ 65536 := by
  exact assemble_result_code_bound assembled

set_option maxHeartbeats 1000000 in
theorem compileImage_codeBound_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) CompileImageCodeBound := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure,
    resultSatisfies_ite,CompileImageCodeBound,assemble_resultSatisfies_iff]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_explicit_full_result_code_bound]

theorem compileImage_codeSegment_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      (fun image => image.codeSegment = 0x2000) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure,
    resultSatisfies_true,resultSatisfies_ite,implies_true,and_true]

theorem compileImage_codeSegment {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    image.codeSegment = 0x2000 := (compileImage_shape compiled).2.1

/-- Every successful full compilation starts at the first native byte. -/
theorem compileImage_entry {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    image.entry = image.layout.codeStart := by
  have shape := compileImage_shape compiled
  exact shape.2.2.2.1.trans (congrArg Layout.codeStart shape.1).symm

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.compileImage_codeSegment
#print axioms SlispCompiler.Correctness.compileImage_entry
#print axioms SlispCompiler.Correctness.buildNativeAssembly_prefix
#print axioms SlispCompiler.Correctness.compileImage_nativeEntry
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntry
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryLoaded
#print axioms SlispCompiler.Correctness.compileImage_shape
#print axioms SlispCompiler.Correctness.compileImage_codeBound_satisfies
#print axioms SlispCompiler.Correctness.compile_layout
#print axioms SlispCompiler.Correctness.compile_default_segment
