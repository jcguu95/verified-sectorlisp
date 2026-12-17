import SlispCompiler.Correctness.AssemblerLabels
import SlispCompiler.Correctness.CompilerInvariant

namespace SlispCompiler.Correctness

open SectorLisp.X86

private def scanLabelPositions : List Asm → Nat × List (Nat × Nat) →
    Result (Nat × List (Nat × Nat))
  | [], state => .ok state
  | item :: items, (offset,labels) =>
    match item with
    | .label id =>
      if labels.any (fun p => p.1 == id) then
        .error (.invalid "duplicate assembly label")
      else scanLabelPositions items (offset+item.size,(id,offset)::labels)
    | _ => scanLabelPositions items (offset+item.size,labels)

private def labelPositionForStep (item : Asm)
    (state : Nat × List (Nat × Nat)) :
    Result (ForInStep (Nat × List (Nat × Nat))) :=
  match item with
  | .label id =>
    if state.2.any (fun p => p.1 == id) then
      .error (.invalid "duplicate assembly label")
    else .ok (.yield (state.1+item.size,(id,state.1)::state.2))
  | _ => .ok (.yield (state.1+item.size,state.2))

private theorem forIn_eq_scanLabelPositions (items : List Asm)
    (state : Nat × List (Nat × Nat)) :
    forIn' items state (fun item _ state => labelPositionForStep item state) =
      scanLabelPositions items state := by
  induction items generalizing state with
  | nil => rfl
  | cons item items ih =>
    rw [List.forIn'_cons]
    cases item with
    | label id =>
      dsimp [labelPositionForStep,scanLabelPositions]
      by_cases duplicate : (state.2.any fun p => p.1 == id) = true
      · simp only [duplicate]
        change Except.bind
          (.error (CompileError.invalid "duplicate assembly label")) _ =
          .error (CompileError.invalid "duplicate assembly label")
        rfl
      · simp only [duplicate]
        change forIn' items
          (state.1+(Asm.label id).size,(id,state.1)::state.2)
          (fun item _ state => labelPositionForStep item state) = _
        exact ih _
    | bytes bytes =>
      dsimp [labelPositionForStep,scanLabelPositions]
      exact ih _
    | jump id =>
      dsimp [labelPositionForStep,scanLabelPositions]
      exact ih _
    | call id =>
      dsimp [labelPositionForStep,scanLabelPositions]
      exact ih _
    | branch condition id =>
      dsimp [labelPositionForStep,scanLabelPositions]
      exact ih _

private theorem labelPositions_eq_scan (base : Nat) (items : List Asm) :
    labelPositions base items =
      Prod.snd <$> scanLabelPositions items (base,[]) := by
  unfold labelPositions
  change Prod.snd <$> forIn' items (base,[])
    (fun item _ state => labelPositionForStep item state) = _
  rw [forIn_eq_scanLabelPositions]

private theorem lookupLabel_any {labels : List (Nat × Nat)} {id offset : Nat}
    (found : lookupLabel labels id = .ok offset) :
    labels.any (fun p => p.1 == id) = true := by
  unfold lookupLabel at found
  cases selected : labels.find? (fun p => p.1 == id) with
  | none => rw [selected] at found; contradiction
  | some pair =>
    have some : (labels.find? (fun p => p.1 == id)).isSome = true := by
      rw [selected]
      rfl
    simpa [List.isSome_find?] using some

private theorem scanLabelPositions_preserves_lookup {items : List Asm}
    {state out : Nat × List (Nat × Nat)} {id offset : Nat}
    (found : lookupLabel state.2 id = .ok offset)
    (scanned : scanLabelPositions items state = .ok out) :
    lookupLabel out.2 id = .ok offset := by
  induction items generalizing state with
  | nil =>
    simp only [scanLabelPositions] at scanned
    injection scanned with outEq
    subst out
    exact found
  | cons item items ih =>
    cases item with
    | label newId =>
      by_cases duplicate : (state.2.any fun p => p.1 == newId) = true
      · simp [scanLabelPositions,duplicate] at scanned
      · have different : newId ≠ id := by
          intro same
          subst newId
          exact duplicate (lookupLabel_any found)
        apply ih (state :=
          (state.1+(Asm.label newId).size,(newId,state.1)::state.2))
        · simpa [lookupLabel,different] using found
        · simpa [scanLabelPositions,duplicate] using scanned
    | bytes bytes =>
      apply ih (state := (state.1+(Asm.bytes bytes).size,state.2))
      · exact found
      · simpa [scanLabelPositions] using scanned
    | jump target =>
      apply ih (state := (state.1+(Asm.jump target).size,state.2))
      · exact found
      · simpa [scanLabelPositions] using scanned
    | call target =>
      apply ih (state := (state.1+(Asm.call target).size,state.2))
      · exact found
      · simpa [scanLabelPositions] using scanned
    | branch condition target =>
      apply ih (state := (state.1+(Asm.branch condition target).size,state.2))
      · exact found
      · simpa [scanLabelPositions] using scanned

/-- A successful lookup in the assembler's local label table remains the first
    matching lookup after the collision-checked external table is appended. -/
theorem lookupLabel_append_of_ok {own external : List (Nat × Nat)}
    {id offset : Nat} (found : lookupLabel own id = .ok offset) :
    lookupLabel (own ++ external) id = .ok offset := by
  unfold lookupLabel at found ⊢
  rw [List.find?_append]
  cases selected : own.find? (fun p => p.1 == id) with
  | none => rw [selected] at found; contradiction
  | some pair =>
    rw [selected] at found
    injection found with offsetEq
    simp [offsetEq]

/-- Label 4 in the fixed native prefix has absolute offset `codeStart+13`,
    independently of the source-dependent assembly suffix. -/
theorem labelPositions_nativeEntry_label4 {source : Image} {body : List Asm}
    {base : Nat} {labels : List (Nat × Nat)}
    (positioned : labelPositions base
      (Full.nativeEntryAssembly source ++ body) = .ok labels) :
    lookupLabel labels 4 = .ok (base+13) := by
  rw [labelPositions_eq_scan] at positioned
  simp only [Full.nativeEntryAssembly,List.cons_append,
    List.nil_append] at positioned
  simp [scanLabelPositions,movImm,wordBytes,Asm.size,registerCode] at positioned
  cases scanned : scanLabelPositions body
      (base+13,
        [(4,base+13),(11,base+12),(3,base+11),(2,base+10),(1,base+9),(0,base)]) with
  | error failure => rw [scanned] at positioned; contradiction
  | ok out =>
    rw [scanned] at positioned
    injection positioned with labelsEq
    subst labels
    apply scanLabelPositions_preserves_lookup
      (items := body)
      (state := (base+13,
        [(4,base+13),(11,base+12),(3,base+11),(2,base+10),(1,base+9),(0,base)]))
      (out := out)
    · simp [lookupLabel]
    · exact scanned

/-- Label 1 is the one-byte return stub immediately following the nine-byte
    native entry sequence. -/
theorem labelPositions_nativeEntry_label1 {source : Image} {body : List Asm}
    {base : Nat} {labels : List (Nat × Nat)}
    (positioned : labelPositions base
      (Full.nativeEntryAssembly source ++ body) = .ok labels) :
    lookupLabel labels 1 = .ok (base+9) := by
  rw [labelPositions_eq_scan] at positioned
  simp only [Full.nativeEntryAssembly,List.cons_append,
    List.nil_append] at positioned
  simp [scanLabelPositions,movImm,wordBytes,Asm.size,registerCode] at positioned
  cases scanned : scanLabelPositions body
      (base+13,
        [(4,base+13),(11,base+12),(3,base+11),(2,base+10),(1,base+9),(0,base)]) with
  | error failure => rw [scanned] at positioned; contradiction
  | ok out =>
    rw [scanned] at positioned
    injection positioned with labelsEq
    subst labels
    apply scanLabelPositions_preserves_lookup
      (items := body)
      (state := (base+13,
        [(4,base+13),(11,base+12),(3,base+11),(2,base+10),(1,base+9),(0,base)]))
      (out := out)
    · simp [lookupLabel]
    · exact scanned

/-- Label 3 is the one-byte stack-error return stub immediately before labels
    11 and 4 in the fixed native entry prefix. -/
theorem labelPositions_nativeEntry_label3 {source : Image} {body : List Asm}
    {base : Nat} {labels : List (Nat × Nat)}
    (positioned : labelPositions base
      (Full.nativeEntryAssembly source ++ body) = .ok labels) :
    lookupLabel labels 3 = .ok (base+11) := by
  rw [labelPositions_eq_scan] at positioned
  simp only [Full.nativeEntryAssembly,List.cons_append,
    List.nil_append] at positioned
  simp [scanLabelPositions,movImm,wordBytes,Asm.size,registerCode] at positioned
  cases scanned : scanLabelPositions body
      (base+13,
        [(4,base+13),(11,base+12),(3,base+11),(2,base+10),(1,base+9),(0,base)]) with
  | error failure => rw [scanned] at positioned; contradiction
  | ok out =>
    rw [scanned] at positioned
    injection positioned with labelsEq
    subst labels
    apply scanLabelPositions_preserves_lookup
      (items := body)
      (state := (base+13,
        [(4,base+13),(11,base+12),(3,base+11),(2,base+10),(1,base+9),(0,base)]))
      (out := out)
    · simp [lookupLabel]
    · exact scanned

/-- Every successful assembly of a `buildNativeAssembly` result exposes the
    compiler's native-Eval label at the exact fixed-prefix offset. -/
theorem buildNativeAssembly_label4 {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    lookupLabel labels 4 = .ok (layout.codeStart+13) := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_prefix built
  obtain ⟨own,positioned,rfl⟩ := assemblerLabelsCorrect assembled
  exact lookupLabel_append_of_ok
    (labelPositions_nativeEntry_label4 positioned)

theorem buildNativeAssembly_label1 {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    lookupLabel labels 1 = .ok (layout.codeStart+9) := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_prefix built
  obtain ⟨own,positioned,rfl⟩ := assemblerLabelsCorrect assembled
  exact lookupLabel_append_of_ok
    (labelPositions_nativeEntry_label1 positioned)

theorem buildNativeAssembly_label3 {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    lookupLabel labels 3 = .ok (layout.codeStart+11) := by
  obtain ⟨body,rfl⟩ := buildNativeAssembly_prefix built
  obtain ⟨own,positioned,rfl⟩ := assemblerLabelsCorrect assembled
  exact lookupLabel_append_of_ok
    (labelPositions_nativeEntry_label3 positioned)

theorem buildAndAssemble_native_label4_satisfies (source : Image)
    (layout : Layout) (external : List (Nat × Nat)) :
    ResultSatisfies (Full.buildNativeAssembly source layout) (fun items =>
      ResultSatisfies (assemble layout items external) (fun result =>
        lookupLabel result.2 4 = .ok (layout.codeStart+13))) := by
  rw [resultSatisfies_iff]
  intro items built
  rw [resultSatisfies_iff]
  intro result assembled
  rcases result with ⟨bytes,labels⟩
  exact buildNativeAssembly_label4 built assembled

set_option maxHeartbeats 1000000 in
theorem compileImage_label4_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      lookupLabel image.labels 4 = .ok (image.entry+13)) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure,
    resultSatisfies_true]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_label4]

theorem compileImage_label4 {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    lookupLabel image.labels 4 = .ok (image.entry+13) :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      lookupLabel output.labels 4 = .ok (output.entry+13))
    (compileImage_label4_satisfies source) compiled

theorem fullCompile_label4 {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    lookupLabel image.labels 4 = .ok (image.entry+13) := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_label4 compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_label3_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      lookupLabel image.labels 3 = .ok (image.entry+11)) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_label3]

theorem compileImage_label3 {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    lookupLabel image.labels 3 = .ok (image.entry+11) :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      lookupLabel output.labels 3 = .ok (output.entry+11))
    (compileImage_label3_satisfies source) compiled

theorem fullCompile_label3 {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    lookupLabel image.labels 3 = .ok (image.entry+11) := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_label3 compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_exit_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      image.exit = image.entry+9) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ buildNativeAssembly_label1]

theorem compileImage_exit {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    image.exit = image.entry+9 :=
  resultSatisfies_of_eq_ok
    (post := fun output : Image =>
      output.exit = output.entry+9)
    (compileImage_exit_satisfies source) compiled

theorem fullCompile_exit {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    image.exit = image.entry+9 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_exit compiled

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.lookupLabel_append_of_ok
#print axioms SlispCompiler.Correctness.labelPositions_nativeEntry_label4
#print axioms SlispCompiler.Correctness.labelPositions_nativeEntry_label1
#print axioms SlispCompiler.Correctness.labelPositions_nativeEntry_label3
#print axioms SlispCompiler.Correctness.buildNativeAssembly_label4
#print axioms SlispCompiler.Correctness.buildNativeAssembly_label1
#print axioms SlispCompiler.Correctness.buildNativeAssembly_label3
#print axioms SlispCompiler.Correctness.compileImage_label4
#print axioms SlispCompiler.Correctness.fullCompile_label4
#print axioms SlispCompiler.Correctness.compileImage_label3
#print axioms SlispCompiler.Correctness.fullCompile_label3
#print axioms SlispCompiler.Correctness.fullCompile_exit
