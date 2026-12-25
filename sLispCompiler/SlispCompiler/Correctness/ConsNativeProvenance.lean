import SlispCompiler.Correctness.FullNativeEntry
import SlispCompiler.Correctness.FullNativeCallFrames
import SlispCompiler.Correctness.RemainingRuntimePatches
import SlispCompiler.Correctness.AssemblerLabels
import SlispCompiler.Correctness.AssemblerBounds

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private def consScanLabels : List Asm → Nat × List (Nat × Nat) →
    Result (Nat × List (Nat × Nat))
  | [], state => .ok state
  | item :: items, (offset,labels) =>
    match item with
    | .label id =>
      if labels.any (fun p => p.1 == id) then
        .error (.invalid "duplicate assembly label")
      else consScanLabels items (offset+item.size,(id,offset)::labels)
    | _ => consScanLabels items (offset+item.size,labels)

private def consLabelStep (item : Asm) (state : Nat × List (Nat × Nat)) :
    Result (ForInStep (Nat × List (Nat × Nat))) :=
  match item with
  | .label id =>
    if state.2.any (fun p => p.1 == id) then
      .error (.invalid "duplicate assembly label")
    else .ok (.yield (state.1+item.size,(id,state.1)::state.2))
  | _ => .ok (.yield (state.1+item.size,state.2))

private theorem consForIn_eq_scan (items : List Asm)
    (state : Nat × List (Nat × Nat)) :
    forIn' items state (fun item _ state => consLabelStep item state) =
      consScanLabels items state := by
  induction items generalizing state with
  | nil => rfl
  | cons item items ih =>
    rw [List.forIn'_cons]
    cases item with
    | label id =>
      dsimp [consLabelStep,consScanLabels]
      by_cases duplicate : (state.2.any fun p => p.1 == id) = true
      · simp only [duplicate]
        rfl
      · simp only [duplicate]
        exact ih _
    | bytes bytes => exact ih _
    | jump id => exact ih _
    | call id => exact ih _
    | branch condition id => exact ih _

private theorem labelPositions_eq_consScan (base : Nat) (items : List Asm) :
    labelPositions base items =
      Prod.snd <$> consScanLabels items (base,[]) := by
  unfold labelPositions
  change Prod.snd <$> forIn' items (base,[])
    (fun item _ state => consLabelStep item state) = _
  rw [consForIn_eq_scan]

private theorem consScan_append (front back : List Asm)
    (state : Nat × List (Nat × Nat)) :
    consScanLabels (front ++ back) state =
      (consScanLabels front state >>= consScanLabels back) := by
  induction front generalizing state with
  | nil => rfl
  | cons item front ih =>
    cases item <;> simp only [List.cons_append,consScanLabels]
    case label id =>
      by_cases duplicate : (state.2.any fun p => p.1 == id) = true
      · simp only [duplicate]
        change Except.error (CompileError.invalid "duplicate assembly label") =
          Except.error (CompileError.invalid "duplicate assembly label")
        rfl
      · simp [duplicate,ih]
    all_goals exact ih _

private theorem consLookup_any {labels : List (Nat × Nat)} {id offset : Nat}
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

private theorem consScan_preserves_lookup {items : List Asm}
    {state out : Nat × List (Nat × Nat)} {id offset : Nat}
    (found : lookupLabel state.2 id = .ok offset)
    (scanned : consScanLabels items state = .ok out) :
    lookupLabel out.2 id = .ok offset := by
  induction items generalizing state with
  | nil =>
    simp only [consScanLabels] at scanned
    injection scanned with outEq
    subst out
    exact found
  | cons item items ih =>
    cases item with
    | label newId =>
      by_cases duplicate : (state.2.any fun p => p.1 == newId) = true
      · simp [consScanLabels,duplicate] at scanned
      · have different : newId ≠ id := by
          intro same
          subst newId
          exact duplicate (consLookup_any found)
        apply ih (state :=
          (state.1+(Asm.label newId).size,(newId,state.1)::state.2))
        · simpa [lookupLabel,different] using found
        · simpa [consScanLabels,duplicate] using scanned
    | bytes bytes =>
      apply ih (state := (state.1+(Asm.bytes bytes).size,state.2))
      · exact found
      · simpa [consScanLabels] using scanned
    | jump target =>
      apply ih (state := (state.1+(Asm.jump target).size,state.2))
      · exact found
      · simpa [consScanLabels] using scanned
    | call target =>
      apply ih (state := (state.1+(Asm.call target).size,state.2))
      · exact found
      · simpa [consScanLabels] using scanned
    | branch condition target =>
      apply ih (state :=
        (state.1+(Asm.branch condition target).size,state.2))
      · exact found
      · simpa [consScanLabels] using scanned

private theorem consScan_offset {items : List Asm}
    {state out : Nat × List (Nat × Nat)}
    (scanned : consScanLabels items state = .ok out) :
    out.1 = state.1 + (items.map Asm.size).sum := by
  induction items generalizing state with
  | nil =>
    simp only [consScanLabels] at scanned
    injection scanned with outEq
    subst out
    simp
  | cons item items ih =>
    cases item with
    | label id =>
      by_cases duplicate : (state.2.any fun p => p.1 == id) = true
      · simp [consScanLabels,duplicate] at scanned
      · have tail := ih (state :=
          (state.1+(Asm.label id).size,(id,state.1)::state.2))
          (by simpa [consScanLabels,duplicate] using scanned)
        simp only [List.map_cons,List.sum_cons]
        omega
    | bytes bytes =>
      have tail := ih (state :=
        (state.1+(Asm.bytes bytes).size,state.2))
        (by simpa [consScanLabels] using scanned)
      simp only [List.map_cons,List.sum_cons]
      omega
    | jump id =>
      have tail := ih (state := (state.1+(Asm.jump id).size,state.2))
        (by simpa [consScanLabels] using scanned)
      simp only [List.map_cons,List.sum_cons]
      omega
    | call id =>
      have tail := ih (state := (state.1+(Asm.call id).size,state.2))
        (by simpa [consScanLabels] using scanned)
      simp only [List.map_cons,List.sum_cons]
      omega
    | branch condition id =>
      have tail := ih (state :=
        (state.1+(Asm.branch condition id).size,state.2))
        (by simpa [consScanLabels] using scanned)
      simp only [List.map_cons,List.sum_cons]
      omega

private theorem labelPositions_split_lookup {base : Nat} {before after : List Asm}
    {id : Nat} {labels : List (Nat × Nat)}
    (positioned : labelPositions base (before ++ .label id :: after) =
      .ok labels) :
    lookupLabel labels id = .ok (base+(before.map Asm.size).sum) := by
  rw [labelPositions_eq_consScan,consScan_append] at positioned
  cases frontScan : consScanLabels before (base,[]) with
  | error failure => rw [frontScan] at positioned; contradiction
  | ok state =>
    rw [frontScan] at positioned
    rcases state with ⟨offset,own⟩
    change Prod.snd <$> (if (own.any fun p => p.1 == id) = true then
      .error (.invalid "duplicate assembly label")
      else consScanLabels after (offset,(id,offset)::own)) = .ok labels at positioned
    by_cases duplicate : (own.any fun p => p.1 == id) = true
    · rw [if_pos duplicate] at positioned
      contradiction
    · rw [if_neg duplicate] at positioned
      cases tailScan : consScanLabels after (offset,(id,offset)::own) with
      | error failure => rw [tailScan] at positioned; contradiction
      | ok out =>
        rw [tailScan] at positioned
        injection positioned with labelsEq
        subst labels
        have offsetEq := consScan_offset frontScan
        change offset = base+(before.map Asm.size).sum at offsetEq
        rw [← offsetEq]
        apply consScan_preserves_lookup (items := after)
          (state := (offset,(id,offset)::own)) (out := out)
        · simp [lookupLabel]
        · exact tailScan

private theorem lookupLabel_append_ok {own external : List (Nat × Nat)}
    {id target : Nat} (found : lookupLabel own id = .ok target) :
    lookupLabel (own ++ external) id = .ok target := by
  unfold lookupLabel at found ⊢
  rw [List.find?_append]
  cases selected : own.find? (fun p => p.1 == id) with
  | none => rw [selected] at found; contradiction
  | some pair =>
    rw [selected] at found
    injection found with targetEq
    simp [targetEq]

/-- Successful assembly exposes the exact address of any explicitly split
    local label.  This public bridge lets later provenance proofs align an
    adjacent relocated instruction with bytes already proved at the label. -/
theorem assemble_split_label_lookup {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {id : Nat}
    (itemsEq : items = before ++ .label id :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    lookupLabel labels id =
      .ok (layout.codeStart+(before.map Asm.size).sum) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  have foundOwn : lookupLabel own id =
      .ok (layout.codeStart+(before.map Asm.size).sum) := by
    apply labelPositions_split_lookup
    exact positioned
  rw [labelsEq]
  exact lookupLabel_append_ok foundOwn

theorem assemble_external_lookup {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    {id target : Nat}
    (externalFound : lookupLabel external id = .ok target)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    lookupLabel labels id = .ok target := by
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  have externalAny : external.any (fun q => q.1 == id) = true :=
    consLookup_any externalFound
  have noCollision :
      own.any (fun p => external.any (fun q => p.1 == q.1)) = false := by
    unfold assemble at assembled
    rw [positioned] at assembled
    dsimp at assembled
    by_cases collision :
        own.any (fun p => external.any (fun q => p.1 == q.1)) = true
    · rw [if_pos collision] at assembled
      contradiction
    · cases value : own.any (fun p => external.any (fun q => p.1 == q.1)) with
      | false => rfl
      | true => exact False.elim (collision value)
  rw [labelsEq]
  unfold lookupLabel at externalFound ⊢
  rw [List.find?_append]
  cases selected : own.find? (fun p => p.1 == id) with
  | none =>
    exact externalFound
  | some pair =>
    have pairPred : (pair.1 == id) = true :=
      List.find?_some (p := fun p : Nat × Nat => p.1 == id)
        (a := pair) selected
    have pairMem : pair ∈ own := List.mem_of_find?_eq_some selected
    have externalPair : external.any (fun q => pair.1 == q.1) = true := by
      have pairEq : pair.1 = id := by simpa using pairPred
      rw [pairEq]
      simpa only [Bool.beq_comm] using externalAny
    have collision :
        own.any (fun p => external.any (fun q => p.1 == q.1)) = true := by
      rw [List.any_eq_true]
      exact ⟨pair,pairMem,externalPair⟩
    rw [collision] at noCollision
    contradiction

private theorem pushBytes_toList_cons (output : Array Byte) (bytes : List Nat) :
    (pushBytes output bytes).toList =
      output.toList ++ bytes.map (BitVec.ofNat 8) := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

private theorem assembleBytesFrom_append_cons {labels : List (Nat × Nat)}
    (front back : List Asm) {offset finalOffset : Nat}
    {output finalOutput : Array Byte}
    (assembled : assembleBytesFrom labels (front ++ back) offset output =
      .ok (finalOffset,finalOutput)) :
    ∃ middleOffset middleOutput,
      assembleBytesFrom labels front offset output =
        .ok (middleOffset,middleOutput) ∧
      assembleBytesFrom labels back middleOffset middleOutput =
        .ok (finalOffset,finalOutput) := by
  induction front generalizing offset output with
  | nil => exact ⟨offset,output,rfl,assembled⟩
  | cons item front ih =>
    cases encoded : encodeAsm labels offset item with
    | error failure => simp [assembleBytesFrom,encoded] at assembled
    | ok bytes =>
      by_cases invalid : bytes.any (fun byte => byte > 255)
      · simp [assembleBytesFrom,encoded,invalid] at assembled
      · have tail : assembleBytesFrom labels (front ++ back)
            (offset+item.size) (pushBytes output bytes) =
            .ok (finalOffset,finalOutput) := by
          simpa [assembleBytesFrom,encoded,invalid] using assembled
        obtain ⟨middleOffset,middleOutput,first,second⟩ := ih tail
        refine ⟨middleOffset,middleOutput,?_,second⟩
        simpa [assembleBytesFrom,encoded,invalid] using first

private theorem assembleBytesFrom_output_prefix_cons {labels : List (Nat × Nat)}
    {items : List Asm} {offset finalOffset : Nat}
    {output finalOutput : Array Byte}
    (assembled : assembleBytesFrom labels items offset output =
      .ok (finalOffset,finalOutput)) :
    ∃ suffix, finalOutput.toList = output.toList ++ suffix := by
  induction items generalizing offset output with
  | nil =>
    simp [assembleBytesFrom] at assembled
    rcases assembled with ⟨rfl,rfl⟩
    exact ⟨[],by simp⟩
  | cons item items ih =>
    cases encoded : encodeAsm labels offset item with
    | error failure => simp [assembleBytesFrom,encoded] at assembled
    | ok bytes =>
      by_cases invalid : bytes.any (fun byte => byte > 255)
      · simp [assembleBytesFrom,encoded,invalid] at assembled
      · obtain ⟨suffix,equal⟩ :=
          ih (by simpa [assembleBytesFrom,encoded,invalid] using assembled)
        refine ⟨bytes.map (BitVec.ofNat 8) ++ suffix,?_⟩
        rw [equal,pushBytes_toList_cons]
        simp [List.append_assoc]

def nativeConsHead : List Asm :=
  [.label 6] ++ Full.stackGuard ++ [.bytes [0x3b,0x0e,0xfe,0xff]]

def nativeConsHeapRouteHead : List Asm :=
  nativeConsHead ++ [.branch .above 2,
    .bytes [0x87,0xf9,0x89,0x0d,0x89,0x01],
    .jump (Full.rawLabel 246)]

private theorem resultMap_consHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++ (nativeConsHead ++ after)) <$> run =
      .ok items) :
    ∃ before after, items = before ++ nativeConsHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before,after,by simp [List.append_assoc]⟩

private theorem resultBindMap_consHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++ (nativeConsHead ++ after)) <$> run value) =
        .ok items) :
    ∃ before after, items = before ++ nativeConsHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value =>
    exact resultMap_consHead built

theorem buildNativeAssemblyBody_consHead {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeConsHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_consHead
  simpa [nativeConsHead,List.append_assoc] using built

/-- A successful complete native builder retains the source-dependent prefix,
    then declares label 6 immediately before the fixed Cons guard and first
    heap-limit comparison bytes. -/
theorem buildNativeAssembly_consHead {source : Image} {layout : Layout}
    {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeConsHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure =>
    rw [bodyResult] at built
    contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,bodyEq⟩ := buildNativeAssemblyBody_consHead bodyResult
    refine ⟨Full.nativeEntryAssembly source ++ before,after,?_⟩
    rw [bodyEq]
    simp [List.append_assoc]

private theorem resultMap_consHeapRouteHead {run : Result (List Asm)}
    {after items : List Asm}
    (built : (fun before => before ++ (nativeConsHeapRouteHead ++ after)) <$> run =
      .ok items) :
    ∃ before after, items = before ++ nativeConsHeapRouteHead ++ after := by
  cases run with
  | error failure => contradiction
  | ok before =>
    injection built with itemsEq
    subst items
    exact ⟨before,after,by simp [List.append_assoc]⟩

private theorem resultBindMap_consHeapRouteHead {α : Type} {first : Result α}
    {run : α → Result (List Asm)} {after items : List Asm}
    (built : (do
      let value ← first
      (fun before => before ++ (nativeConsHeapRouteHead ++ after)) <$> run value) =
        .ok items) :
    ∃ before after, items = before ++ nativeConsHeapRouteHead ++ after := by
  cases first with
  | error failure => contradiction
  | ok value => exact resultMap_consHeapRouteHead built

theorem buildNativeAssemblyBody_consHeapRouteHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssemblyBody source layout = .ok items) :
    ∃ before after, items = before ++ nativeConsHeapRouteHead ++ after := by
  unfold Full.buildNativeAssemblyBody at built
  simp only [List.length_range] at built
  apply resultBindMap_consHeapRouteHead
  simpa [nativeConsHeapRouteHead,nativeConsHead,List.append_assoc] using built

theorem buildNativeAssembly_consHeapRouteHead {source : Image}
    {layout : Layout} {items : List Asm}
    (built : Full.buildNativeAssembly source layout = .ok items) :
    ∃ before after, items = before ++ nativeConsHeapRouteHead ++ after := by
  unfold Full.buildNativeAssembly at built
  cases bodyResult : Full.buildNativeAssemblyBody source layout with
  | error failure => rw [bodyResult] at built; contradiction
  | ok body =>
    rw [bodyResult] at built
    injection built with itemsEq
    subst items
    obtain ⟨before,after,bodyEq⟩ :=
      buildNativeAssemblyBody_consHeapRouteHead bodyResult
    refine ⟨Full.nativeEntryAssembly source ++ before,after,?_⟩
    rw [bodyEq]
    simp [List.append_assoc]

/-- A checked assembly split at a local label followed by literal bytes
    publishes both the resolved label address and those exact bytes at that
    address.  This is independent of any particular compiled example. -/
theorem assemble_label_literal_bytes {layout : Layout} {items before after : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    {id : Nat} {literal : List Nat}
    (itemsEq : items = before ++ .label id :: .bytes literal :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels id = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take literal.length =
        literal.map (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  have foundOwn : lookupLabel own id = .ok target := by
    apply labelPositions_split_lookup
      (before := before) (after := .bytes literal :: after)
    simpa [List.append_assoc] using positioned
  have found : lookupLabel labels id = .ok target := by
    rw [labelsEq]
    exact lookupLabel_append_ok foundOwn
  refine ⟨target,found,by simp [target],?_⟩
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .label id :: .bytes literal :: after) (own ++ external) with
    | error failure =>
      rw [emitted] at assembled
      contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external)
          (front := before) (back := .label id :: .bytes literal :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by
          rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabel : assembleBytesFrom (own ++ external)
            (.bytes literal :: after) target beforeOutput =
              .ok (finalOffset,finalOutput) := by
          exact afterBefore
        change (if literal.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external) after
            (target+literal.length) (pushBytes beforeOutput literal)) =
              .ok (finalOffset,finalOutput) at afterLabel
        by_cases invalid : literal.any (fun byte => byte > 255) = true
        · rw [if_pos invalid] at afterLabel
          contradiction
        · rw [if_neg invalid] at afterLabel
          have afterLiteral : assembleBytesFrom (own ++ external) after
              (target+literal.length) (pushBytes beforeOutput literal) =
                .ok (finalOffset,finalOutput) := afterLabel
          obtain ⟨suffix,finalEq⟩ :=
            assembleBytesFrom_output_prefix_cons afterLiteral
          have literalOutput : (pushBytes beforeOutput literal).toList =
              beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
            pushBytes_toList_cons _ _
          have targetDiff : target-layout.codeStart =
              (before.map Asm.size).sum := by simp [target]
          rw [finalEq,literalOutput,targetDiff,← beforeLength]
          simp

/-- Two adjacent literal instructions following a label are emitted as one
    exact byte window.  This is the reusable bridge for instruction sequences
    that the compiler deliberately keeps as separate `Asm.bytes` nodes. -/
theorem assemble_label_two_literals_bytes {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {id : Nat} {first second : List Nat}
    (itemsEq : items = before ++
      .label id :: .bytes first :: .bytes second :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels id = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take (first.length+second.length) =
        (first ++ second).map (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  have foundOwn : lookupLabel own id = .ok target := by
    apply labelPositions_split_lookup
      (before := before) (after := .bytes first :: .bytes second :: after)
    simpa [List.append_assoc] using positioned
  have found : lookupLabel labels id = .ok target := by
    rw [labelsEq]
    exact lookupLabel_append_ok foundOwn
  refine ⟨target,found,by simp [target],?_⟩
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .label id :: .bytes first :: .bytes second :: after)
        (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .label id :: .bytes first :: .bytes second :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabel : assembleBytesFrom (own ++ external)
            (.bytes first :: .bytes second :: after) target beforeOutput =
              .ok (finalOffset,finalOutput) := afterBefore
        change (if first.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external) (.bytes second :: after)
            (target+first.length) (pushBytes beforeOutput first)) =
              .ok (finalOffset,finalOutput) at afterLabel
        by_cases firstInvalid : first.any (fun byte => byte > 255) = true
        · rw [if_pos firstInvalid] at afterLabel
          contradiction
        · rw [if_neg firstInvalid] at afterLabel
          change (if second.any (fun byte => byte > 255) then
              .error (.invalid "non-byte instruction encoding")
            else assembleBytesFrom (own ++ external) after
              (target+first.length+second.length)
              (pushBytes (pushBytes beforeOutput first) second)) =
                .ok (finalOffset,finalOutput) at afterLabel
          by_cases secondInvalid : second.any (fun byte => byte > 255) = true
          · rw [if_pos secondInvalid] at afterLabel
            contradiction
          · rw [if_neg secondInvalid] at afterLabel
            obtain ⟨suffix,finalEq⟩ :=
              assembleBytesFrom_output_prefix_cons afterLabel
            have firstOutput : (pushBytes beforeOutput first).toList =
                beforeOutput.toList ++ first.map (BitVec.ofNat 8) :=
              pushBytes_toList_cons _ _
            have secondOutput :
                (pushBytes (pushBytes beforeOutput first) second).toList =
                  (pushBytes beforeOutput first).toList ++
                    second.map (BitVec.ofNat 8) :=
              pushBytes_toList_cons _ _
            have targetDiff : target-layout.codeStart =
                (before.map Asm.size).sum := by simp [target]
            rw [finalEq,secondOutput,firstOutput,targetDiff,← beforeLength]
            simp only [List.append_assoc]
            rw [List.drop_append_length]
            rw [← List.append_assoc]
            rw [show first.length+second.length =
              (first.map (BitVec.ofNat 8) ++
                second.map (BitVec.ofNat 8)).length by simp]
            rw [List.take_append_length]
            simp

/-- Three adjacent literal instructions following a label are emitted as one
exact byte window. -/
theorem assemble_label_three_literals_bytes {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {id : Nat} {first second third : List Nat}
    (itemsEq : items = before ++ .label id :: .bytes first ::
      .bytes second :: .bytes third :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels id = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take
          (first.length+second.length+third.length) =
        (first ++ second ++ third).map (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  have foundOwn : lookupLabel own id = .ok target := by
    apply labelPositions_split_lookup
      (before := before)
      (after := .bytes first :: .bytes second :: .bytes third :: after)
    simpa [List.append_assoc] using positioned
  have found : lookupLabel labels id = .ok target := by
    rw [labelsEq]
    exact lookupLabel_append_ok foundOwn
  refine ⟨target,found,by simp [target],?_⟩
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .label id :: .bytes first :: .bytes second ::
          .bytes third :: after) (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .label id :: .bytes first :: .bytes second ::
            .bytes third :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabel : assembleBytesFrom (own ++ external)
            (.bytes first :: .bytes second :: .bytes third :: after)
            target beforeOutput = .ok (finalOffset,finalOutput) := afterBefore
        change (if first.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external)
            (.bytes second :: .bytes third :: after)
            (target+first.length) (pushBytes beforeOutput first)) =
              .ok (finalOffset,finalOutput) at afterLabel
        by_cases firstInvalid : first.any (fun byte => byte > 255) = true
        · rw [if_pos firstInvalid] at afterLabel
          contradiction
        · rw [if_neg firstInvalid] at afterLabel
          change (if second.any (fun byte => byte > 255) then
              .error (.invalid "non-byte instruction encoding")
            else assembleBytesFrom (own ++ external)
              (.bytes third :: after) (target+first.length+second.length)
              (pushBytes (pushBytes beforeOutput first) second)) =
                .ok (finalOffset,finalOutput) at afterLabel
          by_cases secondInvalid : second.any (fun byte => byte > 255) = true
          · rw [if_pos secondInvalid] at afterLabel
            contradiction
          · rw [if_neg secondInvalid] at afterLabel
            change (if third.any (fun byte => byte > 255) then
                .error (.invalid "non-byte instruction encoding")
              else assembleBytesFrom (own ++ external) after
                (target+first.length+second.length+third.length)
                (pushBytes (pushBytes (pushBytes beforeOutput first) second)
                  third)) = .ok (finalOffset,finalOutput) at afterLabel
            by_cases thirdInvalid : third.any (fun byte => byte > 255) = true
            · rw [if_pos thirdInvalid] at afterLabel
              contradiction
            · rw [if_neg thirdInvalid] at afterLabel
              obtain ⟨suffix,finalEq⟩ :=
                assembleBytesFrom_output_prefix_cons afterLabel
              have firstOutput : (pushBytes beforeOutput first).toList =
                  beforeOutput.toList ++ first.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have secondOutput :
                  (pushBytes (pushBytes beforeOutput first) second).toList =
                    (pushBytes beforeOutput first).toList ++
                      second.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have thirdOutput :
                  (pushBytes (pushBytes (pushBytes beforeOutput first) second)
                    third).toList =
                    (pushBytes (pushBytes beforeOutput first) second).toList ++
                      third.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have targetDiff : target-layout.codeStart =
                  (before.map Asm.size).sum := by simp [target]
              rw [finalEq,thirdOutput,secondOutput,firstOutput,targetDiff,
                ← beforeLength]
              simp only [List.append_assoc]
              rw [List.drop_append_length]
              rw [show first.length+second.length+third.length =
                first.length+(second.length+third.length) by omega]
              simpa [List.map_append] using
                (List.take_append_length
                  (l₁ := first.map (BitVec.ofNat 8) ++
                    second.map (BitVec.ofNat 8) ++
                    third.map (BitVec.ofNat 8)) (l₂ := suffix))

/-- Four adjacent literal instructions following a label are emitted as one
exact byte window. -/
theorem assemble_label_four_literals_bytes {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {id : Nat} {first second third fourth : List Nat}
    (itemsEq : items = before ++ .label id :: .bytes first ::
      .bytes second :: .bytes third :: .bytes fourth :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels id = .ok target ∧
      layout.codeStart ≤ target ∧
      target = layout.codeStart+(before.map Asm.size).sum ∧
      (bytes.drop (target-layout.codeStart)).take
          (first.length+second.length+third.length+fourth.length) =
        (first ++ second ++ third ++ fourth).map (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  have foundOwn : lookupLabel own id = .ok target := by
    apply labelPositions_split_lookup
      (before := before) (after := .bytes first :: .bytes second ::
        .bytes third :: .bytes fourth :: after)
    simpa [List.append_assoc] using positioned
  have found : lookupLabel labels id = .ok target := by
    rw [labelsEq]
    exact lookupLabel_append_ok foundOwn
  refine ⟨target,found,by simp [target],rfl,?_⟩
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .label id :: .bytes first :: .bytes second ::
          .bytes third :: .bytes fourth :: after) (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .label id :: .bytes first :: .bytes second ::
            .bytes third :: .bytes fourth :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabel : assembleBytesFrom (own ++ external)
            (.bytes first :: .bytes second :: .bytes third ::
              .bytes fourth :: after) target beforeOutput =
              .ok (finalOffset,finalOutput) := afterBefore
        change (if first.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external)
            (.bytes second :: .bytes third :: .bytes fourth :: after)
            (target+first.length) (pushBytes beforeOutput first)) =
              .ok (finalOffset,finalOutput) at afterLabel
        by_cases firstInvalid : first.any (fun byte => byte > 255) = true
        · rw [if_pos firstInvalid] at afterLabel
          contradiction
        · rw [if_neg firstInvalid] at afterLabel
          change (if second.any (fun byte => byte > 255) then
              .error (.invalid "non-byte instruction encoding")
            else assembleBytesFrom (own ++ external)
              (.bytes third :: .bytes fourth :: after)
              (target+first.length+second.length)
              (pushBytes (pushBytes beforeOutput first) second)) =
                .ok (finalOffset,finalOutput) at afterLabel
          by_cases secondInvalid : second.any (fun byte => byte > 255) = true
          · rw [if_pos secondInvalid] at afterLabel
            contradiction
          · rw [if_neg secondInvalid] at afterLabel
            change (if third.any (fun byte => byte > 255) then
                .error (.invalid "non-byte instruction encoding")
              else assembleBytesFrom (own ++ external)
                (.bytes fourth :: after)
                (target+first.length+second.length+third.length)
                (pushBytes (pushBytes (pushBytes beforeOutput first) second)
                  third)) = .ok (finalOffset,finalOutput) at afterLabel
            by_cases thirdInvalid : third.any (fun byte => byte > 255) = true
            · rw [if_pos thirdInvalid] at afterLabel
              contradiction
            · rw [if_neg thirdInvalid] at afterLabel
              change (if fourth.any (fun byte => byte > 255) then
                  .error (.invalid "non-byte instruction encoding")
                else assembleBytesFrom (own ++ external) after
                  (target+first.length+second.length+third.length+
                    fourth.length)
                  (pushBytes
                    (pushBytes (pushBytes (pushBytes beforeOutput first)
                      second) third) fourth)) =
                    .ok (finalOffset,finalOutput) at afterLabel
              by_cases fourthInvalid :
                  fourth.any (fun byte => byte > 255) = true
              · rw [if_pos fourthInvalid] at afterLabel
                contradiction
              · rw [if_neg fourthInvalid] at afterLabel
                obtain ⟨suffix,finalEq⟩ :=
                  assembleBytesFrom_output_prefix_cons afterLabel
                have firstOutput : (pushBytes beforeOutput first).toList =
                    beforeOutput.toList ++ first.map (BitVec.ofNat 8) :=
                  pushBytes_toList_cons _ _
                have secondOutput :
                    (pushBytes (pushBytes beforeOutput first) second).toList =
                      (pushBytes beforeOutput first).toList ++
                        second.map (BitVec.ofNat 8) :=
                  pushBytes_toList_cons _ _
                have thirdOutput :
                    (pushBytes (pushBytes (pushBytes beforeOutput first) second)
                      third).toList =
                      (pushBytes (pushBytes beforeOutput first) second).toList ++
                        third.map (BitVec.ofNat 8) :=
                  pushBytes_toList_cons _ _
                have fourthOutput :
                    (pushBytes
                      (pushBytes (pushBytes (pushBytes beforeOutput first)
                        second) third) fourth).toList =
                      (pushBytes (pushBytes (pushBytes beforeOutput first) second)
                        third).toList ++ fourth.map (BitVec.ofNat 8) :=
                  pushBytes_toList_cons _ _
                have targetDiff : target-layout.codeStart =
                    (before.map Asm.size).sum := by simp [target]
                rw [finalEq,fourthOutput,thirdOutput,secondOutput,firstOutput,
                  targetDiff,← beforeLength]
                simp only [List.append_assoc]
                rw [List.drop_append_length]
                rw [show first.length+second.length+third.length+fourth.length =
                  first.length+(second.length+(third.length+fourth.length)) by
                    omega]
                simpa [List.map_append] using
                  (List.take_append_length
                    (l₁ := first.map (BitVec.ofNat 8) ++
                      second.map (BitVec.ofNat 8) ++
                      third.map (BitVec.ofNat 8) ++
                      fourth.map (BitVec.ofNat 8)) (l₂ := suffix))

/-- The same checked split extended through the first two bytes of a following
    conditional branch.  The branch target is obtained from relocation, while
    the short conditional prefix is fixed by the assembler encoding. -/
theorem assemble_label_literal_branch_prefix {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {id branchId : Nat} {literal : List Nat}
    {condition : Condition}
    (itemsEq : items = before ++ .label id :: .bytes literal ::
      .branch condition branchId :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target branchTarget,
      lookupLabel labels id = .ok target ∧
      lookupLabel labels branchId = .ok branchTarget ∧
      layout.codeStart ≤ target ∧
      target = layout.codeStart+(before.map Asm.size).sum ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+2) =
        (literal ++ [branchOpcode condition,3]).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+8) =
        (literal ++ [branchOpcode condition,3,0xe9,3,0,0xe9] ++
          relativeBytes branchTarget (target+literal.length+8)).map
            (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  have foundOwn : lookupLabel own id = .ok target := by
    apply labelPositions_split_lookup
      (before := before)
      (after := .bytes literal :: .branch condition branchId :: after)
    simpa [List.append_assoc] using positioned
  have found : lookupLabel labels id = .ok target := by
    rw [labelsEq]
    exact lookupLabel_append_ok foundOwn
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .label id :: .bytes literal ::
          .branch condition branchId :: after) (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .label id :: .bytes literal ::
            .branch condition branchId :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabel : assembleBytesFrom (own ++ external)
            (.bytes literal :: .branch condition branchId :: after)
            target beforeOutput = .ok (finalOffset,finalOutput) := afterBefore
        change (if literal.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external)
            (.branch condition branchId :: after) (target+literal.length)
            (pushBytes beforeOutput literal)) =
              .ok (finalOffset,finalOutput) at afterLabel
        by_cases literalInvalid : literal.any (fun byte => byte > 255) = true
        · rw [if_pos literalInvalid] at afterLabel
          contradiction
        · rw [if_neg literalInvalid] at afterLabel
          cases branchTargetEq : lookupLabel (own ++ external) branchId with
          | error failure =>
            simp [assembleBytesFrom,encodeAsm,branchTargetEq] at afterLabel
          | ok branchTarget =>
            let branchBytes := [branchOpcode condition,3,0xe9,3,0,0xe9] ++
              relativeBytes branchTarget (target+literal.length+8)
            have branchEncoded : encodeAsm (own ++ external)
                (target+literal.length) (.branch condition branchId) =
                  .ok branchBytes := by
              simp [encodeAsm,branchTargetEq,branchBytes]
            by_cases branchInvalid :
                branchBytes.any (fun byte => byte > 255) = true
            · simp [assembleBytesFrom,branchEncoded,branchInvalid] at afterLabel
            · have afterBranch : assembleBytesFrom (own ++ external) after
                  (target+literal.length+8)
                  (pushBytes (pushBytes beforeOutput literal) branchBytes) =
                    .ok (finalOffset,finalOutput) := by
                simpa [assembleBytesFrom,branchEncoded,branchInvalid,Asm.size]
                  using afterLabel
              obtain ⟨suffix,finalEq⟩ :=
                assembleBytesFrom_output_prefix_cons afterBranch
              have literalOutput : (pushBytes beforeOutput literal).toList =
                  beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have branchOutput :
                  (pushBytes (pushBytes beforeOutput literal) branchBytes).toList =
                    (pushBytes beforeOutput literal).toList ++
                      branchBytes.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have targetDiff : target-layout.codeStart =
                  (before.map Asm.size).sum := by simp [target]
              have foundBranch : lookupLabel labels branchId =
                  .ok branchTarget := by
                rw [labelsEq]
                exact branchTargetEq
              refine ⟨target,branchTarget,found,foundBranch,by simp [target],rfl,?_,?_⟩
              · rw [finalEq,branchOutput,literalOutput,targetDiff,← beforeLength]
                simp only [branchBytes,List.map_append,List.append_assoc]
                rw [List.drop_append_length]
                rw [show literal.length+2 =
                  (literal.map (BitVec.ofNat 8)).length+2 by simp]
                rw [List.take_length_add_append]
                simp
              · rw [finalEq,branchOutput,literalOutput,targetDiff,← beforeLength]
                simp only [branchBytes,List.map_append,List.append_assoc]
                rw [List.drop_append_length]
                rw [show literal.length+8 =
                  (literal.map (BitVec.ofNat 8)).length+8 by simp]
                rw [List.take_length_add_append]
                simp [branchBytes,relativeBytes,wordBytes]

/-- A literal block followed by a conditional branch has the same checked
    emission property even when no label occurs at the block boundary.  The
    returned address is computed from the actual preceding assembly items. -/
theorem assemble_literal_branch_prefix {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {branchId : Nat} {literal : List Nat}
    {condition : Condition}
    (itemsEq : items = before ++ .bytes literal ::
      .branch condition branchId :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target branchTarget,
      lookupLabel labels branchId = .ok branchTarget ∧
      target = layout.codeStart+(before.map Asm.size).sum ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+2) =
        (literal ++ [branchOpcode condition,3]).map (BitVec.ofNat 8) ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+8) =
        (literal ++ [branchOpcode condition,3,0xe9,3,0,0xe9] ++
          relativeBytes branchTarget (target+literal.length+8)).map
            (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .bytes literal :: .branch condition branchId :: after)
        (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .bytes literal :: .branch condition branchId :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        change (if literal.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external)
            (.branch condition branchId :: after) (target+literal.length)
            (pushBytes beforeOutput literal)) =
              .ok (finalOffset,finalOutput) at afterBefore
        by_cases literalInvalid : literal.any (fun byte => byte > 255) = true
        · rw [if_pos literalInvalid] at afterBefore
          contradiction
        · rw [if_neg literalInvalid] at afterBefore
          cases branchTargetEq : lookupLabel (own ++ external) branchId with
          | error failure =>
            simp [assembleBytesFrom,encodeAsm,branchTargetEq] at afterBefore
          | ok branchTarget =>
            let branchBytes := [branchOpcode condition,3,0xe9,3,0,0xe9] ++
              relativeBytes branchTarget (target+literal.length+8)
            have branchEncoded : encodeAsm (own ++ external)
                (target+literal.length) (.branch condition branchId) =
                  .ok branchBytes := by
              simp [encodeAsm,branchTargetEq,branchBytes]
            by_cases branchInvalid :
                branchBytes.any (fun byte => byte > 255) = true
            · simp [assembleBytesFrom,branchEncoded,branchInvalid] at afterBefore
            · have afterBranch : assembleBytesFrom (own ++ external) after
                  (target+literal.length+8)
                  (pushBytes (pushBytes beforeOutput literal) branchBytes) =
                    .ok (finalOffset,finalOutput) := by
                simpa [assembleBytesFrom,branchEncoded,branchInvalid,Asm.size]
                  using afterBefore
              obtain ⟨suffix,finalEq⟩ :=
                assembleBytesFrom_output_prefix_cons afterBranch
              have literalOutput : (pushBytes beforeOutput literal).toList =
                  beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have branchOutput :
                  (pushBytes (pushBytes beforeOutput literal) branchBytes).toList =
                    (pushBytes beforeOutput literal).toList ++
                      branchBytes.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have targetDiff : target-layout.codeStart =
                  (before.map Asm.size).sum := by simp [target]
              have foundBranch : lookupLabel labels branchId =
                  .ok branchTarget := by
                rw [labelsEq]
                exact branchTargetEq
              refine ⟨target,branchTarget,foundBranch,rfl,?_,?_⟩
              · rw [finalEq,branchOutput,literalOutput,targetDiff,← beforeLength]
                simp only [branchBytes,List.map_append,List.append_assoc]
                rw [List.drop_append_length]
                rw [show literal.length+2 =
                  (literal.map (BitVec.ofNat 8)).length+2 by simp]
                rw [List.take_length_add_append]
                simp
              · rw [finalEq,branchOutput,literalOutput,targetDiff,← beforeLength]
                simp only [branchBytes,List.map_append,List.append_assoc]
                rw [List.drop_append_length]
                rw [show literal.length+8 =
                  (literal.map (BitVec.ofNat 8)).length+8 by simp]
                rw [List.take_length_add_append]
                simp [branchBytes,relativeBytes,wordBytes]

/-- A literal block followed by a relocated near jump emits its complete
    checked byte prefix at the address computed from the preceding items. -/
theorem assemble_literal_jump_prefix {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {jumpId : Nat} {literal : List Nat}
    (itemsEq : items = before ++ .bytes literal :: .jump jumpId :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target jumpTarget,
      lookupLabel labels jumpId = .ok jumpTarget ∧
      target = layout.codeStart+(before.map Asm.size).sum ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+3) =
        (literal ++ [0xe9] ++
          relativeBytes jumpTarget (target+literal.length+3)).map
            (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .bytes literal :: .jump jumpId :: after) (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .bytes literal :: .jump jumpId :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        change (if literal.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external) (.jump jumpId :: after)
            (target+literal.length) (pushBytes beforeOutput literal)) =
              .ok (finalOffset,finalOutput) at afterBefore
        by_cases literalInvalid : literal.any (fun byte => byte > 255) = true
        · rw [if_pos literalInvalid] at afterBefore
          contradiction
        · rw [if_neg literalInvalid] at afterBefore
          cases jumpTargetEq : lookupLabel (own ++ external) jumpId with
          | error failure =>
            simp [assembleBytesFrom,encodeAsm,jumpTargetEq] at afterBefore
          | ok jumpTarget =>
            let jumpBytes := [0xe9] ++ relativeBytes jumpTarget
              (target+literal.length+3)
            have jumpEncoded : encodeAsm (own ++ external)
                (target+literal.length) (.jump jumpId) = .ok jumpBytes := by
              simp [encodeAsm,jumpTargetEq,jumpBytes]
            by_cases jumpInvalid :
                jumpBytes.any (fun byte => byte > 255) = true
            · simp [assembleBytesFrom,jumpEncoded,jumpInvalid] at afterBefore
            · have afterJump : assembleBytesFrom (own ++ external) after
                  (target+literal.length+3)
                  (pushBytes (pushBytes beforeOutput literal) jumpBytes) =
                    .ok (finalOffset,finalOutput) := by
                simpa [assembleBytesFrom,jumpEncoded,jumpInvalid,Asm.size]
                  using afterBefore
              obtain ⟨suffix,finalEq⟩ :=
                assembleBytesFrom_output_prefix_cons afterJump
              have literalOutput : (pushBytes beforeOutput literal).toList =
                  beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have jumpOutput :
                  (pushBytes (pushBytes beforeOutput literal) jumpBytes).toList =
                    (pushBytes beforeOutput literal).toList ++
                      jumpBytes.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have targetDiff : target-layout.codeStart =
                  (before.map Asm.size).sum := by simp [target]
              have foundJump : lookupLabel labels jumpId = .ok jumpTarget := by
                rw [labelsEq]
                exact jumpTargetEq
              refine ⟨target,jumpTarget,foundJump,rfl,?_⟩
              rw [finalEq,jumpOutput,literalOutput,targetDiff,← beforeLength]
              simp only [jumpBytes,List.map_append,List.append_assoc]
              rw [List.drop_append_length]
              rw [show literal.length+3 =
                (literal.map (BitVec.ofNat 8)).length+3 by simp]
              rw [List.take_length_add_append]
              simp [jumpBytes,relativeBytes,wordBytes]

/-- A literal block followed by a relocated near call emits its complete
    checked byte prefix at the address computed from the preceding items. -/
theorem assemble_literal_call_prefix {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {callId : Nat} {literal : List Nat}
    (itemsEq : items = before ++ .bytes literal :: .call callId :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target callTarget,
      lookupLabel labels callId = .ok callTarget ∧
      target = layout.codeStart+(before.map Asm.size).sum ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+3) =
        (literal ++ [0xe8] ++
          relativeBytes callTarget (target+literal.length+3)).map
            (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .bytes literal :: .call callId :: after) (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .bytes literal :: .call callId :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        change (if literal.any (fun byte => byte > 255) then
            .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own ++ external) (.call callId :: after)
            (target+literal.length) (pushBytes beforeOutput literal)) =
              .ok (finalOffset,finalOutput) at afterBefore
        by_cases literalInvalid : literal.any (fun byte => byte > 255) = true
        · rw [if_pos literalInvalid] at afterBefore
          contradiction
        · rw [if_neg literalInvalid] at afterBefore
          cases callTargetEq : lookupLabel (own ++ external) callId with
          | error failure =>
            simp [assembleBytesFrom,encodeAsm,callTargetEq] at afterBefore
          | ok callTarget =>
            let callBytes := [0xe8] ++ relativeBytes callTarget
              (target+literal.length+3)
            have callEncoded : encodeAsm (own ++ external)
                (target+literal.length) (.call callId) = .ok callBytes := by
              simp [encodeAsm,callTargetEq,callBytes]
            by_cases callInvalid :
                callBytes.any (fun byte => byte > 255) = true
            · simp [assembleBytesFrom,callEncoded,callInvalid] at afterBefore
            · have afterCall : assembleBytesFrom (own ++ external) after
                  (target+literal.length+3)
                  (pushBytes (pushBytes beforeOutput literal) callBytes) =
                    .ok (finalOffset,finalOutput) := by
                simpa [assembleBytesFrom,callEncoded,callInvalid,Asm.size]
                  using afterBefore
              obtain ⟨suffix,finalEq⟩ :=
                assembleBytesFrom_output_prefix_cons afterCall
              have literalOutput : (pushBytes beforeOutput literal).toList =
                  beforeOutput.toList ++ literal.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have callOutput :
                  (pushBytes (pushBytes beforeOutput literal) callBytes).toList =
                    (pushBytes beforeOutput literal).toList ++
                      callBytes.map (BitVec.ofNat 8) :=
                pushBytes_toList_cons _ _
              have targetDiff : target-layout.codeStart =
                  (before.map Asm.size).sum := by simp [target]
              have foundCall : lookupLabel labels callId = .ok callTarget := by
                rw [labelsEq]
                exact callTargetEq
              refine ⟨target,callTarget,foundCall,rfl,?_⟩
              rw [finalEq,callOutput,literalOutput,targetDiff,← beforeLength]
              simp only [callBytes,List.map_append,List.append_assoc]
              rw [List.drop_append_length]
              rw [show literal.length+3 =
                (literal.map (BitVec.ofNat 8)).length+3 by simp]
              rw [List.take_length_add_append]
              simp [callBytes,relativeBytes,wordBytes]

/-- Label-resolving wrapper for a literal block followed by a relocated call. -/
theorem assemble_label_literal_call_prefix {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {id callId : Nat} {literal : List Nat}
    (itemsEq : items = before ++
      .label id :: .bytes literal :: .call callId :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target callTarget,
      lookupLabel labels id = .ok target ∧
      lookupLabel labels callId = .ok callTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take (literal.length+3) =
        (literal ++ [0xe8] ++
          relativeBytes callTarget (target+literal.length+3)).map
            (BitVec.ofNat 8) := by
  have callShape : items = (before ++ [.label id]) ++
      .bytes literal :: .call callId :: after := by
    simpa [List.append_assoc] using itemsEq
  obtain ⟨callSite,callTarget,callFound,callSiteEq,window⟩ :=
    assemble_literal_call_prefix callShape assembled
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  have ownFound : lookupLabel own id =
      .ok (layout.codeStart+(before.map Asm.size).sum) := by
    apply labelPositions_split_lookup
      (before := before) (after := .bytes literal :: .call callId :: after)
    simpa [itemsEq,List.append_assoc] using positioned
  have found : lookupLabel labels id =
      .ok (layout.codeStart+(before.map Asm.size).sum) := by
    rw [labelsEq]
    exact lookupLabel_append_ok ownFound
  have callSiteValue : callSite =
      layout.codeStart+(before.map Asm.size).sum := by
    rw [callSiteEq]
    simp [Asm.size]
  rw [callSiteValue] at window
  exact ⟨_,callTarget,found,callFound,by simp,window⟩

/-- A checked conditional branch followed immediately by an unconditional
    jump emits the complete eleven-byte left/right routing block.  Both near
    targets come from the successful relocation table. -/
theorem assemble_branch_jump_bytes {layout : Layout}
    {items before after : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte} {branchId jumpId : Nat} {condition : Condition}
    (itemsEq : items = before ++
      .branch condition branchId :: .jump jumpId :: after)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ branchTarget jumpTarget,
      lookupLabel labels branchId = .ok branchTarget ∧
      lookupLabel labels jumpId = .ok jumpTarget ∧
      (bytes.drop (before.map Asm.size).sum).take 11 =
        ([branchOpcode condition,3,0xe9,3,0,0xe9] ++
          relativeBytes branchTarget
            (layout.codeStart+(before.map Asm.size).sum+8) ++
          [0xe9] ++ relativeBytes jumpTarget
            (layout.codeStart+(before.map Asm.size).sum+11)).map
              (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let offset := layout.codeStart+(before.map Asm.size).sum
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ .branch condition branchId :: .jump jumpId :: after)
        (own ++ external) with
    | error failure => rw [emitted] at assembled; contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external) (front := before)
          (back := .branch condition branchId :: .jump jumpId :: after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = offset := by rw [beforeSize.1]
        have beforeArraySize : beforeOutput.size =
            (before.map Asm.size).sum := by
          simpa using beforeSize.2
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          simpa using beforeArraySize
        rw [beforeOffsetEq] at afterBefore
        cases branchTargetEq : lookupLabel (own ++ external) branchId with
        | error failure =>
          simp [assembleBytesFrom,encodeAsm,branchTargetEq] at afterBefore
        | ok branchTarget =>
          let branchBytes := [branchOpcode condition,3,0xe9,3,0,0xe9] ++
            relativeBytes branchTarget (offset+8)
          have branchEncoded : encodeAsm (own ++ external) offset
              (.branch condition branchId) = .ok branchBytes := by
            simp [encodeAsm,branchTargetEq,branchBytes]
          by_cases branchInvalid :
              branchBytes.any (fun byte => byte > 255) = true
          · simp [assembleBytesFrom,branchEncoded,branchInvalid] at afterBefore
          · have afterBranch : assembleBytesFrom (own ++ external)
                (.jump jumpId :: after) (offset+8)
                (pushBytes beforeOutput branchBytes) =
                  .ok (finalOffset,finalOutput) := by
              simpa [assembleBytesFrom,branchEncoded,branchInvalid,Asm.size]
                using afterBefore
            cases jumpTargetEq : lookupLabel (own ++ external) jumpId with
            | error failure =>
              simp [assembleBytesFrom,encodeAsm,jumpTargetEq] at afterBranch
            | ok jumpTarget =>
              let jumpBytes := [0xe9] ++ relativeBytes jumpTarget (offset+11)
              have jumpEncoded : encodeAsm (own ++ external) (offset+8)
                  (.jump jumpId) = .ok jumpBytes := by
                simp [encodeAsm,jumpTargetEq,jumpBytes]
              by_cases jumpInvalid :
                  jumpBytes.any (fun byte => byte > 255) = true
              · simp [assembleBytesFrom,jumpEncoded,jumpInvalid] at afterBranch
              · have afterJump : assembleBytesFrom (own ++ external) after
                    (offset+11)
                    (pushBytes (pushBytes beforeOutput branchBytes) jumpBytes) =
                      .ok (finalOffset,finalOutput) := by
                  simpa [assembleBytesFrom,jumpEncoded,jumpInvalid,Asm.size]
                    using afterBranch
                obtain ⟨suffix,finalEq⟩ :=
                  assembleBytesFrom_output_prefix_cons afterJump
                have branchOutput :
                    (pushBytes beforeOutput branchBytes).toList =
                      beforeOutput.toList ++
                        branchBytes.map (BitVec.ofNat 8) :=
                  pushBytes_toList_cons _ _
                have jumpOutput :
                    (pushBytes (pushBytes beforeOutput branchBytes)
                      jumpBytes).toList =
                        (pushBytes beforeOutput branchBytes).toList ++
                          jumpBytes.map (BitVec.ofNat 8) :=
                  pushBytes_toList_cons _ _
                have foundBranch : lookupLabel labels branchId =
                    .ok branchTarget := by
                  rw [labelsEq]
                  exact branchTargetEq
                have foundJump : lookupLabel labels jumpId = .ok jumpTarget := by
                  rw [labelsEq]
                  exact jumpTargetEq
                refine ⟨branchTarget,jumpTarget,foundBranch,foundJump,?_⟩
                rw [finalEq,jumpOutput,branchOutput,← beforeLength]
                simp [branchBytes,jumpBytes,offset,relativeBytes,wordBytes,
                  List.append_assoc,beforeArraySize]

/-- Successful assembly resolves native label 6 to the source-dependent Cons
    entry and emits the exact four-byte stack guard there. -/
theorem assemble_nativeCons_label6_guardBranch_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 6 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 6 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
          BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03] ∧
      (bytes.drop ((target-layout.codeStart)+6)).take 3 =
        [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
          BitVec.ofNat 8 0x00] ∧
      (bytes.drop ((target-layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum)).take 4 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,
          BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff] := by
  obtain ⟨before,after,itemsEq⟩ := buildNativeAssembly_consHead built
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  let target := layout.codeStart+(before.map Asm.size).sum
  have foundOwn : lookupLabel own 6 = .ok target := by
    apply labelPositions_split_lookup
      (before := before)
      (after := Full.stackGuard ++ [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after)
    simpa [nativeConsHead,List.append_assoc] using positioned
  have found : lookupLabel labels 6 = .ok target := by
    rw [labelsEq]
    exact lookupLabel_append_ok foundOwn
  refine ⟨target,found,by simp [target],?_⟩
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
  · rw [if_pos collision] at assembled
    contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout
        (before ++ nativeConsHead ++ after) (own ++ external) with
    | error failure =>
      rw [emitted] at assembled
      contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset > layout.codeLimit
      · rw [if_pos overflow] at assembled
        contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes = finalOutput.toList :=
          (congrArg Prod.fst (Except.ok.inj assembled)).symm
        rw [bytesEq]
        unfold assembleBytes at emitted
        have beforeSplit := assembleBytesFrom_append_cons
          (labels := own ++ external)
          (front := before) (back := nativeConsHead ++ after)
          (by simpa [List.append_assoc] using emitted)
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,afterBefore⟩ :=
          beforeSplit
        have beforeSize := assembleBytesFrom_size beforeEmission
        have beforeOffsetEq : beforeOffset = target := by
          rw [beforeSize.1]
        have beforeLength : beforeOutput.toList.length =
            (before.map Asm.size).sum := by
          have arraySize : beforeOutput.size = (before.map Asm.size).sum := by
            rw [beforeSize.2]
            simp
          simpa using arraySize
        rw [beforeOffsetEq] at afterBefore
        have afterLabelWith : assembleBytesFrom (own ++ external)
            (.label 6 ::
              (Full.stackGuard ++ [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after))
            target beforeOutput = .ok (finalOffset,finalOutput) := by
          simpa [nativeConsHead,List.append_assoc] using afterBefore
        have labelFrame : assembleBytesFrom (own ++ external)
            (.label 6 ::
              (Full.stackGuard ++ [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after))
            target beforeOutput =
            assembleBytesFrom (own ++ external)
              (Full.stackGuard ++ [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after)
              target beforeOutput := by rfl
        have afterLabel : assembleBytesFrom (own ++ external)
            (Full.stackGuard ++ [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after)
            target beforeOutput = .ok (finalOffset,finalOutput) := by
          rw [← labelFrame]
          exact afterLabelWith
        have guardSplit := assembleBytesFrom_append_cons
          (labels := own ++ external)
          (front := [.bytes [0x3b,0x26,0xfc,0xff]])
          (back := [.branch .below 3] ++
            [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after)
          (by simpa [Full.stackGuard,List.append_assoc] using afterLabel)
        obtain ⟨guardOffset,guardOutput,guardEmission,afterGuard⟩ := guardSplit
        have guardOutputEq : guardOutput.toList = beforeOutput.toList ++
            [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
              BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
          simp [assembleBytesFrom] at guardEmission
          rcases guardEmission with ⟨rfl,rfl⟩
          exact pushBytes_toList_cons _ _
        have branchSplit := assembleBytesFrom_append_cons
          (labels := own ++ external)
          (front := [.branch .below 3])
          (back := [.bytes [0x3b,0x0e,0xfe,0xff]] ++ after) afterGuard
        obtain ⟨branchOffset,branchOutput,branchEmission,afterBranch⟩ := branchSplit
        cases branchTarget : lookupLabel (own ++ external) 3 with
        | error failure =>
          simp [assembleBytesFrom,encodeAsm,branchTarget] at branchEmission
        | ok address =>
          let branchBytes := [0x72,3,0xe9,3,0,0xe9] ++
            relativeBytes address (guardOffset+8)
          have branchEncoded : encodeAsm (own ++ external) guardOffset
              (.branch .below 3) = .ok branchBytes := by
            simp [encodeAsm,branchTarget,branchBytes,branchOpcode]
          by_cases invalid : branchBytes.any (fun byte => byte > 255)
          · simp [assembleBytesFrom,branchEncoded,invalid] at branchEmission
          · simp [assembleBytesFrom,branchEncoded,invalid] at branchEmission
            rcases branchEmission with ⟨rfl,rfl⟩
            have branchOutputEq :
                (pushBytes guardOutput branchBytes).toList =
                  guardOutput.toList ++ branchBytes.map (BitVec.ofNat 8) :=
              pushBytes_toList_cons _ _
            have heapSplit := assembleBytesFrom_append_cons
              (labels := own ++ external)
              (front := [.bytes [0x3b,0x0e,0xfe,0xff]])
              (back := after) afterBranch
            obtain ⟨heapOffset,heapOutput,heapEmission,afterHeap⟩ := heapSplit
            have heapOutputEq : heapOutput.toList =
                (pushBytes guardOutput branchBytes).toList ++
                  [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,
                    BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff] := by
              simp [assembleBytesFrom] at heapEmission
              rcases heapEmission with ⟨rfl,rfl⟩
              exact pushBytes_toList_cons _ _
            obtain ⟨tail,finalEq⟩ :=
              assembleBytesFrom_output_prefix_cons afterHeap
            have targetDiff : target-layout.codeStart =
                (before.map Asm.size).sum := by
              simp [target]
            have branchOutputLength :
                (pushBytes guardOutput branchBytes).toList.length =
                  (before.map Asm.size).sum +
                    (Full.stackGuard.map Asm.size).sum := by
              rw [branchOutputEq,guardOutputEq]
              simp [beforeLength,branchBytes,Full.stackGuard,Asm.size,
                relativeBytes,wordBytes]
            constructor
            · rw [finalEq,heapOutputEq,branchOutputEq,guardOutputEq,targetDiff]
              simp [beforeLength,branchBytes]
            · constructor
              · rw [finalEq,heapOutputEq,branchOutputEq,guardOutputEq,targetDiff]
                rw [← beforeLength]
                simp only [List.append_assoc]
                rw [List.drop_length_add_append]
                simp [branchBytes]
              · rw [finalEq,heapOutputEq,targetDiff,← branchOutputLength]
                simp

theorem assemble_nativeCons_label6_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target, lookupLabel labels 6 = .ok target ∧
      layout.codeStart ≤ target ∧
      (bytes.drop (target-layout.codeStart)).take 4 =
        [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
          BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
  obtain ⟨target,found,bound,prefix6,_trampoline,_heap⟩ :=
    assemble_nativeCons_label6_guardBranch_bytes built assembled
  refine ⟨target,found,bound,?_⟩
  have selected := congrArg (List.take 4) prefix6
  calc
    (bytes.drop (target-layout.codeStart)).take 4 =
        ((bytes.drop (target-layout.codeStart)).take 6).take 4 := by
          simp [List.take_take]
    _ = _ := by simpa using selected

/-- The heap-limit comparison is followed by the actual expanded `JA` macro.
    Both label 6 and the overflow-return label 2 are taken from the successful
    assembler relocation table. -/
theorem assemble_nativeCons_heapBranch_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target overflowTarget,
      lookupLabel labels 6 = .ok target ∧
      lookupLabel labels 2 = .ok overflowTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum)).take 6 =
        [0x3b,0x0e,0xfe,0xff,0x77,0x03].map (BitVec.ofNat 8) ∧
      (bytes.drop ((target-layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum)).take 12 =
        ([0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00,0xe9] ++
          relativeBytes overflowTarget
            (target+(Full.stackGuard.map Asm.size).sum+12)).map
              (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_consHeapRouteHead built
  let afterGuard : List Asm :=
    [.bytes [0x3b,0x0e,0xfe,0xff],.branch .above 2,
      .bytes [0x87,0xf9,0x89,0x0d,0x89,0x01],
      .jump (Full.rawLabel 246)] ++ after
  have labelShape : items = before ++ .label 6 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 :: afterGuard := by
    simpa [nativeConsHeapRouteHead,nativeConsHead,afterGuard,
      Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,_guardTarget,found,_guardFound,bound,targetEq,
      _guardPrefix,_guardFull⟩ :=
    assemble_label_literal_branch_prefix labelShape assembled
  let beforeHeap := before ++ [.label 6] ++ Full.stackGuard
  have heapShape : items = beforeHeap ++
      .bytes [0x3b,0x0e,0xfe,0xff] :: .branch .above 2 ::
      ([.bytes [0x87,0xf9,0x89,0x0d,0x89,0x01],
        .jump (Full.rawLabel 246)] ++ after) := by
    simpa [beforeHeap,nativeConsHeapRouteHead,nativeConsHead,
      Full.stackGuard,List.append_assoc] using shape
  obtain ⟨heapAddress,overflowTarget,overflowFound,heapAddressEq,
      prefixCode,fullCode⟩ := assemble_literal_branch_prefix heapShape assembled
  have addressEq : heapAddress =
      target+(Full.stackGuard.map Asm.size).sum := by
    rw [heapAddressEq,targetEq]
    simp [beforeHeap,Full.stackGuard,Asm.size]
    omega
  have dropEq : heapAddress-layout.codeStart =
      (target-layout.codeStart)+(Full.stackGuard.map Asm.size).sum := by
    omega
  have nextEq : heapAddress+[0x3b,0x0e,0xfe,0xff].length+8 =
      target+(Full.stackGuard.map Asm.size).sum+12 := by
    simp
    omega
  rw [dropEq] at prefixCode fullCode
  rw [nextEq] at fullCode
  refine ⟨target,overflowTarget,found,overflowFound,bound,?_,?_⟩
  · simpa [branchOpcode] using prefixCode
  · simpa [branchOpcode,Nat.add_assoc] using fullCode

/-- The successful allocation route contains the three original Cons-prefix
    instructions followed by a relocated near jump to runtime offset 246. -/
theorem assemble_nativeCons_allocation_bytes {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target tailTarget,
      lookupLabel labels 6 = .ok target ∧
      lookupLabel labels (Full.rawLabel 246) = .ok tailTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+12)).take 9 =
        ([0x87,0xf9,0x89,0x0d,0x89,0x01,0xe9] ++
          relativeBytes tailTarget
            (target+(Full.stackGuard.map Asm.size).sum+21)).map
              (BitVec.ofNat 8) := by
  obtain ⟨before,after,shape⟩ := buildNativeAssembly_consHeapRouteHead built
  let afterGuard : List Asm :=
    [.bytes [0x3b,0x0e,0xfe,0xff],.branch .above 2,
      .bytes [0x87,0xf9,0x89,0x0d,0x89,0x01],
      .jump (Full.rawLabel 246)] ++ after
  have labelShape : items = before ++ .label 6 ::
      .bytes [0x3b,0x26,0xfc,0xff] :: .branch .below 3 :: afterGuard := by
    simpa [nativeConsHeapRouteHead,nativeConsHead,afterGuard,
      Full.stackGuard,List.append_assoc] using shape
  obtain ⟨target,_guardTarget,found,_guardFound,bound,targetEq,
      _guardPrefix,_guardFull⟩ :=
    assemble_label_literal_branch_prefix labelShape assembled
  let beforeAllocation := before ++ [.label 6] ++ Full.stackGuard ++
    [.bytes [0x3b,0x0e,0xfe,0xff],.branch .above 2]
  have allocationShape : items = beforeAllocation ++
      .bytes [0x87,0xf9,0x89,0x0d,0x89,0x01] ::
      .jump (Full.rawLabel 246) :: after := by
    simpa [beforeAllocation,nativeConsHeapRouteHead,nativeConsHead,
      Full.stackGuard,List.append_assoc] using shape
  obtain ⟨allocationAddress,tailTarget,tailFound,allocationAddressEq,code⟩ :=
    assemble_literal_jump_prefix allocationShape assembled
  have addressEq : allocationAddress =
      target+(Full.stackGuard.map Asm.size).sum+12 := by
    rw [allocationAddressEq,targetEq]
    simp [beforeAllocation,Full.stackGuard,Asm.size]
    omega
  have dropEq : allocationAddress-layout.codeStart =
      (target-layout.codeStart)+(Full.stackGuard.map Asm.size).sum+12 := by
    omega
  have nextEq : allocationAddress+
      [0x87,0xf9,0x89,0x0d,0x89,0x01].length+3 =
        target+(Full.stackGuard.map Asm.size).sum+21 := by
    simp
    omega
  rw [dropEq] at code
  rw [nextEq] at code
  refine ⟨target,tailTarget,found,tailFound,bound,?_⟩
  simpa [Nat.add_assoc] using code

def NativeConsCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 6 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeConsCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeConsCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeConsCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeCons_label6_bytes]

theorem compileImage_nativeConsCode {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    NativeConsCodeProvenance image :=
  resultSatisfies_of_eq_ok (compileImage_nativeConsCode_satisfies source) compiled

theorem fullCompile_nativeConsCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeConsCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_nativeConsCode compiled

def NativeConsGuardBranchCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 6 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop (target-image.layout.codeStart)).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeConsGuardBranchCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeConsGuardBranchCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeConsGuardBranchCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeCons_label6_guardBranch_bytes]

theorem fullCompile_nativeConsGuardBranchCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeConsGuardBranchCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeConsGuardBranchCode_satisfies source) compiled

def NativeConsHeapCmpCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 6 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,
        BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff]

def nativeConsHeapBranchBytes (target overflowTarget : Nat) : List Nat :=
  [0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00,0xe9] ++
    relativeBytes overflowTarget
      (target+(Full.stackGuard.map Asm.size).sum+12)

def NativeConsHeapBranchCodeProvenance (image : Image) : Prop :=
  ∃ target overflowTarget,
    lookupLabel image.labels 6 = .ok target ∧
    lookupLabel image.labels 2 = .ok overflowTarget ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum)).take 12 =
        (nativeConsHeapBranchBytes target overflowTarget).map
          (BitVec.ofNat 8)

def nativeConsAllocationBytes (target tailTarget : Nat) : List Nat :=
  [0x87,0xf9,0x89,0x0d,0x89,0x01,0xe9] ++
    relativeBytes tailTarget
      (target+(Full.stackGuard.map Asm.size).sum+21)

def NativeConsAllocationCodeProvenance (image : Image) : Prop :=
  ∃ target tailTarget,
    lookupLabel image.labels 6 = .ok target ∧
    lookupLabel image.labels (Full.rawLabel 246) = .ok tailTarget ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum+12)).take 9 =
        (nativeConsAllocationBytes target tailTarget).map (BitVec.ofNat 8)

theorem assemble_nativeCons_allocation_code {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target tailTarget,
      lookupLabel labels 6 = .ok target ∧
      lookupLabel labels (Full.rawLabel 246) = .ok tailTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+12)).take 9 =
          (nativeConsAllocationBytes target tailTarget).map
            (BitVec.ofNat 8) := by
  obtain ⟨target,tailTarget,found,tailFound,bound,code⟩ :=
    assemble_nativeCons_allocation_bytes built assembled
  exact ⟨target,tailTarget,found,tailFound,bound,by
    simpa [nativeConsAllocationBytes] using code⟩

theorem assemble_rawLabel246 {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset))) = .ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 246) = .ok 246 := by
  apply assemble_external_lookup (assembled := assembled)
  rfl

theorem assemble_nativeCons_heapBranch_code {source : Image} {layout : Layout}
    {items : List Asm} {external labels : List (Nat × Nat)}
    {bytes : List Byte}
    (built : Full.buildNativeAssembly source layout = .ok items)
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    ∃ target overflowTarget,
      lookupLabel labels 6 = .ok target ∧
      lookupLabel labels 2 = .ok overflowTarget ∧
      layout.codeStart ≤ target ∧
      (bytes.drop ((target-layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum)).take 12 =
          (nativeConsHeapBranchBytes target overflowTarget).map
            (BitVec.ofNat 8) := by
  obtain ⟨target,overflowTarget,found,overflowFound,bound,_prefix,full⟩ :=
    assemble_nativeCons_heapBranch_bytes built assembled
  exact ⟨target,overflowTarget,found,overflowFound,bound,by
    simpa [nativeConsHeapBranchBytes] using full⟩

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeConsHeapBranchCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeConsHeapBranchCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeConsHeapBranchCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeCons_heapBranch_code]

theorem fullCompile_nativeConsHeapBranchCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeConsHeapBranchCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeConsHeapBranchCode_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeConsAllocationCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeConsAllocationCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeConsAllocationCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeCons_allocation_code]

theorem fullCompile_nativeConsAllocationCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeConsAllocationCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeConsAllocationCode_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_rawLabel246_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      lookupLabel image.labels (Full.rawLabel 246) = .ok 246) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_rawLabel246]

theorem fullCompile_rawLabel246 {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    lookupLabel image.labels (Full.rawLabel 246) = .ok 246 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (post := fun image =>
        lookupLabel image.labels (Full.rawLabel 246) = .ok 246)
      (compileImage_rawLabel246_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeConsHeapCmpCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) NativeConsHeapCmpCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeConsHeapCmpCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeCons_label6_guardBranch_bytes]

theorem fullCompile_nativeConsHeapCmpCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeConsHeapCmpCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeConsHeapCmpCode_satisfies source) compiled

def NativeConsGuardSkipCodeProvenance (image : Image) : Prop :=
  ∃ target, lookupLabel image.labels 6 = .ok target ∧
    image.layout.codeStart ≤ target ∧
    (image.code.drop ((target-image.layout.codeStart)+6)).take 3 =
      [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00]

set_option maxHeartbeats 1000000 in
theorem compileImage_nativeConsGuardSkipCode_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source)
      NativeConsGuardSkipCodeProvenance := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff,NativeConsGuardSkipCodeProvenance]
  grind (gen := 30) (splits := 30) (ematch := 20) only
    [→ assemble_nativeCons_label6_guardBranch_bytes]

theorem fullCompile_nativeConsGuardSkipCode {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeConsGuardSkipCodeProvenance image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact resultSatisfies_of_eq_ok
      (compileImage_nativeConsGuardSkipCode_satisfies source) compiled

def NativeConsGuardLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
      BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff][i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

private theorem nativeConsSlice_getElem? {code : List Byte} {base target i : Nat}
    (baseBound : base ≤ target)
    (guard : (code.drop (target-base)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff])
    {byte : Byte}
    (selected : [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
      BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff][i]? = some byte) :
    code[(target-base)+i]? = some byte := by
  have bound : i < 4 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) guard
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  exact same

theorem nativeConsGuardLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (found : lookupLabel image.labels 6 = .ok target)
    (baseBound : image.layout.codeStart ≤ target)
    (guard : (image.code.drop (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff])
    (loaded : CodeBytesLoaded image machine) :
    NativeConsGuardLoaded image machine target := by
  intro i byte selected
  have codeByte := nativeConsSlice_getElem? baseBound guard selected
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte codeByte
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

def NativeConsGuardBranchLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
      BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
      BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03][i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+i))) = byte

theorem nativeConsGuardBranchLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop (target-image.layout.codeStart)).take 6 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff,
        BitVec.ofNat 8 0x72,BitVec.ofNat 8 0x03])
    (loaded : CodeBytesLoaded image machine) :
    NativeConsGuardBranchLoaded image machine target := by
  intro i byte selected
  have bound : i < 6 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+i) = target+i := by omega
  simpa [address] using memoryByte

def NativeConsHeapCmpLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,
      BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff][i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16
        (target+(Full.stackGuard.map Asm.size).sum+i))) = byte

theorem nativeConsHeapCmpLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,
        BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff])
    (loaded : CodeBytesLoaded image machine) :
    NativeConsHeapCmpLoaded image machine target := by
  intro i byte selected
  have bound : i < 4 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded
    ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+i) =
      target+(Full.stackGuard.map Asm.size).sum+i := by omega
  simpa [address] using memoryByte

def NativeConsHeapBranchLoaded (image : Image) (machine : State)
    (target overflowTarget : Nat) : Prop :=
  ∀ i byte,
    ((nativeConsHeapBranchBytes target overflowTarget).map
      (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16
        (target+(Full.stackGuard.map Asm.size).sum+i))) = byte

theorem nativeConsHeapBranchLoaded_of_code {image : Image} {machine : State}
    {target overflowTarget : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum)).take 12 =
        (nativeConsHeapBranchBytes target overflowTarget).map
          (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeConsHeapBranchLoaded image machine target overflowTarget := by
  intro i byte selected
  have bound : i < 12 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeConsHeapBranchBytes,relativeBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded
    ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+i) =
      target+(Full.stackGuard.map Asm.size).sum+i := by omega
  simpa [address] using memoryByte

theorem NativeConsHeapBranchLoaded.memory_frame {image : Image}
    {before after : State} {target overflowTarget : Nat}
    (loaded : NativeConsHeapBranchLoaded image before target overflowTarget)
    (memory : after.memory = before.memory) :
    NativeConsHeapBranchLoaded image after target overflowTarget := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

def NativeConsHeapSkipLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
      BitVec.ofNat 8 0x00][i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16
        (target+(Full.stackGuard.map Asm.size).sum+6+i))) = byte

theorem nativeConsHeapSkipLoaded_of_branch
    {image : Image} {machine : State} {target overflowTarget : Nat}
    (loaded : NativeConsHeapBranchLoaded image machine target overflowTarget) :
    NativeConsHeapSkipLoaded image machine target := by
  intro i byte selected
  have old := loaded (6+i) byte (by
    have bound : i < 3 := (List.getElem?_eq_some_iff.mp selected).1
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with equal | equal | equal <;> subst i <;>
      simpa [nativeConsHeapBranchBytes,relativeBytes,wordBytes] using selected)
  simpa [Nat.add_assoc] using old

def NativeConsAllocationLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    ((nativeConsAllocationBytes target 246).map (BitVec.ofNat 8))[i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16
        (target+(Full.stackGuard.map Asm.size).sum+12+i))) = byte

theorem nativeConsAllocationLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum+12)).take 9 =
        (nativeConsAllocationBytes target 246).map (BitVec.ofNat 8))
    (loaded : CodeBytesLoaded image machine) :
    NativeConsAllocationLoaded image machine target := by
  intro i byte selected
  have bound : i < 9 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeConsAllocationBytes,relativeBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded
    ((target-image.layout.codeStart)+
      (Full.stackGuard.map Asm.size).sum+12+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+
        (Full.stackGuard.map Asm.size).sum+12+i) =
      target+(Full.stackGuard.map Asm.size).sum+12+i := by omega
  simpa [address] using memoryByte

theorem NativeConsAllocationLoaded.memory_frame {image : Image}
    {before after : State} {target : Nat}
    (loaded : NativeConsAllocationLoaded image before target)
    (memory : after.memory = before.memory) :
    NativeConsAllocationLoaded image after target := by
  intro i byte selected
  rw [memory]
  exact loaded i byte selected

theorem NativeConsAllocationLoaded.data_word_frame {image : Image}
    {before after : State} {target : Nat} {offset value : Word}
    (loaded : NativeConsAllocationLoaded image before target)
    (executionSegment : image.executionSegment = 0x2000)
    (dataSegment : before.segments .ds = 0x07c0)
    (bound : target+(Full.stackGuard.map Asm.size).sum+21 ≤ 65536)
    (memory : after.memory = write16 before.memory
      (physical (before.segments .ds) offset) value) :
    NativeConsAllocationLoaded image after target := by
  intro i byte selected
  have inside : i < 9 := by
    have lengthBound := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeConsAllocationBytes,relativeBytes,wordBytes] using lengthBound
  have separated := fullCodeAddress_stackWord_separated
    (offset := target+(Full.stackGuard.map Asm.size).sum+12+i)
    (by omega) offset
  rw [memory,executionSegment,dataSegment]
  rw [write16_frame (by simpa using separated.1)
    (by simpa using separated.2)]
  simpa [executionSegment] using loaded i byte selected

def NativeConsGuardSkipLoaded (image : Image) (machine : State)
    (target : Nat) : Prop :=
  ∀ i byte,
    [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
      BitVec.ofNat 8 0x00][i]? = some byte →
    machine.memory (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (target+6+i))) = byte

theorem nativeConsGuardSkipLoaded_of_code {image : Image} {machine : State}
    {target : Nat}
    (baseBound : image.layout.codeStart ≤ target)
    (code : (image.code.drop ((target-image.layout.codeStart)+6)).take 3 =
      [BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,
        BitVec.ofNat 8 0x00])
    (loaded : CodeBytesLoaded image machine) :
    NativeConsGuardSkipLoaded image machine target := by
  intro i byte selected
  have bound : i < 3 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) code
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have memoryByte := loaded ((target-image.layout.codeStart)+6+i) byte same
  have address : image.layout.codeStart+
      ((target-image.layout.codeStart)+6+i) = target+6+i := by omega
  simpa [address] using memoryByte

/-- The first instruction after native label 6 is exactly the shared unsigned
    stack-guard comparison.  This is a decoder certificate, not a proof of the
    whole Cons procedure. -/
theorem nativeCons_label6_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x3b,0x26,0xfc,0xff] ++ suffix) =
      some (.base (.base (.base (.core (.alu .cmp (.reg .sp)
        (.memory ⟨none,none,BitVec.ofNat 16 0xfffc,.ds⟩))))),4) := by
  rfl

def nativeConsCmpInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.alu .cmp (.reg .sp)
    (.memory ⟨none,none,BitVec.ofNat 16 0xfffc,.ds⟩))))

theorem fetch_nativeCons_guard {image : Image} {machine : State} {target : Nat}
    (loaded : NativeConsGuardLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    (fetch machine).take 4 = [0x3b,0x26,0xfc,0xff] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 4 = [0,1,2,3] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 target + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+i) := BitVec.ofNat_add_ofNat target i
  rw [address 0,address 1,address 2,address 3]
  have b0 := loaded 0 (BitVec.ofNat 8 0x3b) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x26) (by rfl)
  have b2 := loaded 2 (BitVec.ofNat 8 0xfc) (by rfl)
  have b3 := loaded 3 (BitVec.ofNat 8 0xff) (by rfl)
  simp only [b0,b1,b2,b3,BitVec.toNat_ofNat]

theorem nativeCons_label6_cmp_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsCmpInstruction 4 machine) := by
  have fetched := fetch_nativeCons_guard loaded cs ip
  have decoded := nativeCons_label6_decode ((fetch machine).drop 4)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsCmpInstruction,4,decoded,
    .base false nativeConsCmpInstruction 4 machine⟩

theorem nativeCons_cmp_memory (machine : State) :
    (RuntimeCore.execute false nativeConsCmpInstruction 4 machine).memory =
      machine.memory := by rfl

theorem nativeCons_cmp_segments (machine : State) :
    (RuntimeCore.execute false nativeConsCmpInstruction 4 machine).segments =
      machine.segments := by rfl

theorem nativeCons_cmp_registers (machine : State) :
    (RuntimeCore.execute false nativeConsCmpInstruction 4 machine).regs =
      machine.regs := by rfl

theorem nativeCons_label6_guardBranch_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x72,0x03] ++ suffix) =
      some (.base (.base (.base (.core
        (.branch .below (signedByte 0x03))))),2) := by
  rfl

def nativeConsGuardBranchInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .below (signedByte 0x03))))

theorem fetch_nativeCons_guardBranch {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    (fetch machine).take 2 = [0x72,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+4) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+(4+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  have b4 := loaded 4 (BitVec.ofNat 8 0x72) (by rfl)
  have b5 := loaded 5 (BitVec.ofNat 8 0x03) (by rfl)
  rw [b4,b5]
  decide

theorem nativeCons_label6_guardBranch_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardBranchLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine) := by
  have fetched := fetch_nativeCons_guardBranch loaded cs ip
  have decoded := nativeCons_label6_guardBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsGuardBranchInstruction,2,decoded,
    .base false nativeConsGuardBranchInstruction 2 machine⟩

theorem nativeCons_guardBranch_flags (machine : State) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).flags =
      machine.flags := by
  by_cases taken : conditionHolds machine.flags .below = true <;>
    simp [nativeConsGuardBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,taken]

theorem nativeCons_guardBranch_ip (machine : State) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).ip =
      if machine.flags.carry then machine.ip + 2 + signedByte 0x03
      else machine.ip + 2 := by
  cases carry : machine.flags.carry <;>
    simp [nativeConsGuardBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,carry]

theorem nativeCons_label6_heapCmp_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x3b,0x0e,0xfe,0xff] ++ suffix) =
      some (.base (.base (.base (.core (.alu .cmp (.reg .cx)
        (.memory ⟨none,none,BitVec.ofNat 16 0xfffe,.ds⟩))))),4) := by
  rfl

def nativeConsHeapCmpInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.alu .cmp (.reg .cx)
    (.memory ⟨none,none,BitVec.ofNat 16 0xfffe,.ds⟩))))

theorem fetch_nativeCons_heapCmp {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsHeapCmpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum)) :
    (fetch machine).take 4 = [0x3b,0x0e,0xfe,0xff] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 4 = [0,1,2,3] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1,address 2,address 3]
  have b0 := loaded 0 (BitVec.ofNat 8 0x3b) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x0e) (by rfl)
  have b2 := loaded 2 (BitVec.ofNat 8 0xfe) (by rfl)
  have b3 := loaded 3 (BitVec.ofNat 8 0xff) (by rfl)
  simp only [b0,b1,b2,b3,BitVec.toNat_ofNat]

theorem nativeCons_label6_heapCmp_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsHeapCmpLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine) := by
  have fetched := fetch_nativeCons_heapCmp loaded cs ip
  have decoded := nativeCons_label6_heapCmp_decode ((fetch machine).drop 4)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsHeapCmpInstruction,4,decoded,
    .base false nativeConsHeapCmpInstruction 4 machine⟩

theorem nativeCons_heapCmp_memory (machine : State) :
    (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).memory =
      machine.memory := by rfl

theorem nativeCons_heapCmp_ip (machine : State) :
    (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).ip =
      machine.ip + BitVec.ofNat 16 4 := by rfl

theorem nativeCons_heapCmp_segments (machine : State) :
    (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).segments =
      machine.segments := by rfl

theorem nativeCons_heapCmp_registers (machine : State) :
    (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).regs =
      machine.regs := by rfl

theorem nativeCons_heapCmp_carry (machine : State) :
    (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 machine).flags.carry =
        true ↔
      (machine.regs .cx).toNat <
        (loadWord machine .ds (BitVec.ofNat 16 0xfffe)).toNat := by
  change (aluFlags .cmp (machine.regs .cx)
    (loadWord machine .ds (BitVec.ofNat 16 0xfffe)) machine.flags).carry =
      true ↔ _
  exact cmp_carry _ _ _

theorem nativeCons_label6_heapBranch_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x77,0x03] ++ suffix) =
      some (.base (.base (.base (.core
        (.branch .above (signedByte 0x03))))),2) := by
  rfl

def nativeConsHeapBranchInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.branch .above (signedByte 0x03))))

theorem fetch_nativeCons_heapBranch {image : Image} {machine : State}
    {target overflowTarget : Nat}
    (loaded : NativeConsHeapBranchLoaded image machine target overflowTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+4)) :
    (fetch machine).take 2 = [0x77,0x03] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum+4) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+(4+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  have b4 := loaded 4 (BitVec.ofNat 8 0x77) (by
    simp [nativeConsHeapBranchBytes])
  have b5 := loaded 5 (BitVec.ofNat 8 0x03) (by
    simp [nativeConsHeapBranchBytes])
  rw [b4,b5]
  decide

theorem nativeCons_heapBranch_step {image : Image} {machine : State}
    {target overflowTarget : Nat}
    (loaded : NativeConsHeapBranchLoaded image machine target overflowTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+4)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine) := by
  have fetched := fetch_nativeCons_heapBranch loaded cs ip
  have decoded := nativeCons_label6_heapBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsHeapBranchInstruction,2,decoded,
    .base false nativeConsHeapBranchInstruction 2 machine⟩

theorem nativeCons_heapBranch_ip (machine : State) :
    (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine).ip =
      if !(machine.flags.carry || machine.flags.zero)
      then machine.ip+2+signedByte 0x03 else machine.ip+2 := by
  cases carry : machine.flags.carry <;> cases zero : machine.flags.zero <;>
    simp [nativeConsHeapBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,carry,zero]

theorem nativeCons_heapBranch_ip_of_carry {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+4))
    (carry : machine.flags.carry = true) :
    (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine).ip =
      BitVec.ofNat 16
        (target+(Full.stackGuard.map Asm.size).sum+6) := by
  rw [nativeCons_heapBranch_ip,carry]
  simp [ip,BitVec.ofNat_add_ofNat]

theorem nativeCons_heapBranch_memory (machine : State) :
    (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine).memory =
      machine.memory := by
  by_cases taken : conditionHolds machine.flags .above = true <;>
    simp [nativeConsHeapBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,taken,setIp]

theorem nativeCons_heapBranch_segments (machine : State) :
    (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine).segments =
      machine.segments := by
  by_cases taken : conditionHolds machine.flags .above = true <;>
    simp [nativeConsHeapBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,taken,setIp]

theorem nativeCons_heapBranch_registers (machine : State) :
    (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine).regs =
      machine.regs := by
  by_cases taken : conditionHolds machine.flags .above = true <;>
    simp [nativeConsHeapBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,taken,setIp]

def nativeConsGuardSkipInstruction : RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16 3)

theorem fetch_nativeCons_guardSkip {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardSkipLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+6) + BitVec.ofNat 16 i =
        BitVec.ofNat 16 (target+6+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0xe9) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x03) (by rfl)
  have b2 := loaded 2 (BitVec.ofNat 8 0x00) (by rfl)
  simp only [b0,b1,b2,BitVec.toNat_ofNat]

theorem nativeCons_guardSkip_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0xe9,0x03,0x00] ++ suffix) =
      some (.base nativeConsGuardSkipInstruction,3) := by rfl

theorem nativeCons_guardSkip_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsGuardSkipLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine) := by
  have fetched := fetch_nativeCons_guardSkip loaded cs ip
  have decoded := nativeCons_guardSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsGuardSkipInstruction,3,decoded,
    .base false nativeConsGuardSkipInstruction 3 machine⟩

theorem fetch_nativeCons_heapSkip {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsHeapSkipLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+6)) :
    (fetch machine).take 3 = [0xe9,0x03,0x00] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum+6) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+6+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1,address 2]
  have b0 := loaded 0 (BitVec.ofNat 8 0xe9) (by rfl)
  have b1 := loaded 1 (BitVec.ofNat 8 0x03) (by rfl)
  have b2 := loaded 2 (BitVec.ofNat 8 0x00) (by rfl)
  simp only [b0,b1,b2,BitVec.toNat_ofNat]

theorem nativeCons_heapSkip_step {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeConsHeapSkipLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+6)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine) := by
  have fetched := fetch_nativeCons_heapSkip loaded cs ip
  have decoded := nativeCons_guardSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsGuardSkipInstruction,3,decoded,
    .base false nativeConsGuardSkipInstruction 3 machine⟩

def nativeConsAllocationXchgInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.xchgReg .di .cx)))

def nativeConsAllocationFirstStoreInstruction : RuntimeCore.Instruction :=
  .base (.base (.core
    (.mov (.memory ⟨some .di,none,0,.ds⟩) (.reg .cx))))

def nativeConsAllocationSecondStoreInstruction : RuntimeCore.Instruction :=
  .base (.base (.core
    (.mov (.memory ⟨some .bx,some .di,0,.ds⟩) (.reg .ax))))

def nativeConsAllocationJumpInstruction (target : Nat) : RuntimeCore.Instruction :=
  .jumpRelative (BitVec.ofNat 16
    (246+65536-(target+(Full.stackGuard.map Asm.size).sum+21)))

theorem nativeCons_allocationXchg_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x87,0xf9] ++ suffix) =
      some (.base nativeConsAllocationXchgInstruction,2) := by rfl

theorem nativeCons_allocationFirstStore_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x89,0x0d] ++ suffix) =
      some (.base nativeConsAllocationFirstStoreInstruction,2) := by rfl

theorem nativeCons_allocationSecondStore_decode (suffix : List Nat) :
    ArchitectureCore.decode ([0x89,0x01] ++ suffix) =
      some (.base nativeConsAllocationSecondStoreInstruction,2) := by rfl

theorem nativeCons_allocationJump_decode (target : Nat) (suffix : List Nat) :
    ArchitectureCore.decode
      (([0xe9] ++ relativeBytes 246
        (target+(Full.stackGuard.map Asm.size).sum+21)) ++ suffix) =
      some (.base (nativeConsAllocationJumpInstruction target),3) := by
  simpa [nativeConsAllocationJumpInstruction,Nat.add_assoc] using
    resolvedRuntimePatch_prefix_decode
      (target+(Full.stackGuard.map Asm.size).sum+18) 246 suffix

theorem fetch_nativeCons_allocationXchg {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+12)) :
    (fetch machine).take 2 = [0x87,0xf9] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum+12) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12+i) := by
    rw [BitVec.ofNat_add_ofNat]
  rw [address 0,address 1]
  rw [loaded 0 (BitVec.ofNat 8 0x87) (by
      simp [nativeConsAllocationBytes]),
    loaded 1 (BitVec.ofNat 8 0xf9) (by
      simp [nativeConsAllocationBytes])]
  decide

theorem fetch_nativeCons_allocationFirstStore {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+14)) :
    (fetch machine).take 2 = [0x89,0x0d] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum+14) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12+(2+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  rw [loaded 2 (BitVec.ofNat 8 0x89) (by
      simp [nativeConsAllocationBytes]),
    loaded 3 (BitVec.ofNat 8 0x0d) (by
      simp [nativeConsAllocationBytes])]
  decide

theorem fetch_nativeCons_allocationSecondStore {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+16)) :
    (fetch machine).take 2 = [0x89,0x01] := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 2 = [0,1] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum+16) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12+(4+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1]
  rw [loaded 4 (BitVec.ofNat 8 0x89) (by
      simp [nativeConsAllocationBytes]),
    loaded 5 (BitVec.ofNat 8 0x01) (by
      simp [nativeConsAllocationBytes])]
  decide

theorem fetch_nativeCons_allocationJump {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+18)) :
    (fetch machine).take 3 = [0xe9] ++ relativeBytes 246
      (target+(Full.stackGuard.map Asm.size).sum+21) := by
  unfold fetch
  rw [← List.map_take]
  have range : (List.range 6).take 3 = [0,1,2] := by decide
  rw [range]
  simp only [List.map_cons,List.map_nil]
  rw [cs,ip]
  have address (i : Nat) :
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum+18) +
          BitVec.ofNat 16 i =
        BitVec.ofNat 16
          (target+(Full.stackGuard.map Asm.size).sum+12+(6+i)) := by
    rw [BitVec.ofNat_add_ofNat]
    apply congrArg
    omega
  rw [address 0,address 1,address 2]
  have b0 := loaded 6 (BitVec.ofNat 8 0xe9) (by
    simp [nativeConsAllocationBytes])
  have b1 := loaded 7 (BitVec.ofNat 8
      ((246+65536-(target+(Full.stackGuard.map Asm.size).sum+21))%256)) (by
    simp [nativeConsAllocationBytes,relativeBytes,wordBytes])
  have b2 := loaded 8 (BitVec.ofNat 8
      ((246+65536-(target+(Full.stackGuard.map Asm.size).sum+21))%65536/256%256)) (by
    simp [nativeConsAllocationBytes,relativeBytes,wordBytes])
  rw [b0,b1,b2]
  simp [relativeBytes,wordBytes,BitVec.toNat_ofNat]

theorem nativeCons_allocationXchg_step {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+12)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2 machine) := by
  have fetched := fetch_nativeCons_allocationXchg loaded cs ip
  have decoded := nativeCons_allocationXchg_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsAllocationXchgInstruction,2,decoded,
    .base false nativeConsAllocationXchgInstruction 2 machine⟩

theorem nativeCons_allocationFirstStore_step {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+14)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
        machine) := by
  have fetched := fetch_nativeCons_allocationFirstStore loaded cs ip
  have decoded := nativeCons_allocationFirstStore_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsAllocationFirstStoreInstruction,2,decoded,
    .base false nativeConsAllocationFirstStoreInstruction 2 machine⟩

theorem nativeCons_allocationSecondStore_step {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+16)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
        machine) := by
  have fetched := fetch_nativeCons_allocationSecondStore loaded cs ip
  have decoded := nativeCons_allocationSecondStore_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base nativeConsAllocationSecondStoreInstruction,2,decoded,
    .base false nativeConsAllocationSecondStoreInstruction 2 machine⟩

theorem nativeCons_allocationJump_step {image : Image} {machine : State}
    {target : Nat} (loaded : NativeConsAllocationLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+18)) :
    ArchitectureCore.Step machine
      (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
        machine) := by
  have fetched := fetch_nativeCons_allocationJump loaded cs ip
  have decoded := nativeCons_allocationJump_decode target ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ⟨.base (nativeConsAllocationJumpInstruction target),3,decoded,
    .base false (nativeConsAllocationJumpInstruction target) 3 machine⟩

theorem nativeCons_allocationXchg_ip (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2 machine).ip =
      machine.ip+2 := by rfl

theorem nativeCons_allocationFirstStore_ip (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
      machine).ip = machine.ip+2 := by rfl

theorem nativeCons_allocationSecondStore_ip (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
      machine).ip = machine.ip+2 := by rfl

theorem nativeCons_allocationXchg_memory (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2
      machine).memory = machine.memory := by rfl

theorem nativeCons_allocationXchg_segments (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2
      machine).segments = machine.segments := by rfl

theorem nativeCons_allocationFirstStore_memory (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
      machine).memory = write16 machine.memory
        (physical (machine.segments .ds) (machine.regs .di))
        (machine.regs .cx) := by
  simp [nativeConsAllocationFirstStoreInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
    readOperand,effectiveOffset,storeWord,setMemory,setIp]

theorem nativeCons_allocationFirstStore_segments (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
      machine).segments = machine.segments := by rfl

theorem nativeCons_allocationSecondStore_memory (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
      machine).memory = write16 machine.memory
        (physical (machine.segments .ds)
          (machine.regs .bx+machine.regs .di))
        (machine.regs .ax) := by
  simp [nativeConsAllocationSecondStoreInstruction,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,
    readOperand,effectiveOffset,storeWord,setMemory,setIp,BitVec.add_comm]

theorem nativeCons_allocationSecondStore_segments (machine : State) :
    (RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
      machine).segments = machine.segments := by rfl

theorem nativeCons_allocationJump_ip {machine : State} {target : Nat}
    (bound : target+(Full.stackGuard.map Asm.size).sum+21 ≤ 65536)
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+18)) :
    (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
      machine).ip = BitVec.ofNat 16 246 := by
  exact resolvedRuntimePatch_execute_ip machine
    (target+(Full.stackGuard.map Asm.size).sum+18) 246 (by omega) ip

theorem nativeCons_allocationJump_memory (machine : State) (target : Nat) :
    (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
      machine).memory = machine.memory := by rfl

theorem nativeCons_allocationJump_segments (machine : State) (target : Nat) :
    (RuntimeCore.execute false (nativeConsAllocationJumpInstruction target) 3
      machine).segments = machine.segments := by rfl

theorem nativeCons_allocationPrefix_eq_cons3 (machine : State) :
    RuntimeCore.execute false nativeConsAllocationSecondStoreInstruction 2
      (RuntimeCore.execute false nativeConsAllocationFirstStoreInstruction 2
        (RuntimeCore.execute false nativeConsAllocationXchgInstruction 2 machine)) =
      cons3 machine := by rfl

theorem nativeCons_guardBranch_ip_of_not_carry {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+4))
    (carry : machine.flags.carry = false) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).ip =
      BitVec.ofNat 16 (target+6) := by
  rw [nativeCons_guardBranch_ip,carry]
  simp [ip,BitVec.ofNat_add_ofNat]

theorem nativeCons_guardSkip_ip {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16 (target+6)) :
    (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine).ip =
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) := by
  simp [nativeConsGuardSkipInstruction,RuntimeCore.execute,setIp,ip,
    BitVec.ofNat_add_ofNat,Full.stackGuard,Asm.size]

theorem nativeCons_heapSkip_ip {machine : State} {target : Nat}
    (ip : machine.ip = BitVec.ofNat 16
      (target+(Full.stackGuard.map Asm.size).sum+6)) :
    (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine).ip =
      BitVec.ofNat 16
        (target+(Full.stackGuard.map Asm.size).sum+12) := by
  simp [nativeConsGuardSkipInstruction,RuntimeCore.execute,setIp,ip,
    BitVec.ofNat_add_ofNat]

theorem nativeCons_guardBranch_memory (machine : State) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).memory =
      machine.memory := by
  by_cases taken : conditionHolds machine.flags .below = true <;>
    simp [nativeConsGuardBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,taken,setIp]

theorem nativeCons_guardBranch_segments (machine : State) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).segments =
      machine.segments := by
  by_cases taken : conditionHolds machine.flags .below = true <;>
    simp [nativeConsGuardBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,taken,setIp]

theorem nativeCons_guardBranch_registers (machine : State) :
    (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine).regs =
      machine.regs := by
  by_cases taken : conditionHolds machine.flags .below = true <;>
    simp [nativeConsGuardBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,taken,setIp]

theorem nativeCons_guardSkip_memory (machine : State) :
    (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine).memory =
      machine.memory := by
  simp [nativeConsGuardSkipInstruction,RuntimeCore.execute,setIp]

theorem nativeCons_guardSkip_segments (machine : State) :
    (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine).segments =
      machine.segments := by
  simp [nativeConsGuardSkipInstruction,RuntimeCore.execute,setIp]

theorem nativeCons_guardSkip_registers (machine : State) :
    (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 machine).regs =
      machine.regs := by
  simp [nativeConsGuardSkipInstruction,RuntimeCore.execute,setIp]

theorem fullCompile_nativeCons_label6_cmp_step {text : String} {image : Image}
    {machine : State}
    (compiled : Full.compile text = .ok image)
    (loaded : CodeBytesLoaded image machine)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      (machine.ip = BitVec.ofNat 16 target →
        ArchitectureCore.Step machine
          (RuntimeCore.execute false nativeConsCmpInstruction 4 machine)) := by
  obtain ⟨target,found,baseBound,guard⟩ := fullCompile_nativeConsCode compiled
  refine ⟨target,found,?_ ⟩
  intro ip
  apply nativeCons_label6_cmp_step
    (nativeConsGuardLoaded_of_code found baseBound guard loaded) cs ip

def fullCompileConsLabel6State (image : Image) (target : Nat) : State :=
  setIp (loadBiosImage image) (BitVec.ofNat 16 target)

theorem fullCompile_loadBiosImage_consLabel6_cmp_step
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Step (fullCompileConsLabel6State image target)
        (RuntimeCore.execute false nativeConsCmpInstruction 4
          (fullCompileConsLabel6State image target)) := by
  have loader := loaderCorrect text image compiled
  obtain ⟨target,found,baseBound,guard⟩ := fullCompile_nativeConsCode compiled
  refine ⟨target,found,?_⟩
  have loadedState : CodeBytesLoaded image
      (fullCompileConsLabel6State image target) := by
    intro i byte selected
    simpa [fullCompileConsLabel6State,setIp] using
      loader.2.2.2.2.2.2.1 i byte selected
  have csState : (fullCompileConsLabel6State image target).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [fullCompileConsLabel6State,setIp] using loader.2.1
  exact nativeCons_label6_cmp_step
    (nativeConsGuardLoaded_of_code found baseBound guard loadedState)
    csState rfl

def fullCompileConsLabel6AfterCmp (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsCmpInstruction 4
    (fullCompileConsLabel6State image target)

def fullCompileConsLabel6AfterGuardBranch (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (fullCompileConsLabel6AfterCmp image target)

def fullCompileConsLabel6AfterGuardSkip (image : Image) (target : Nat) : State :=
  RuntimeCore.execute false nativeConsGuardSkipInstruction 3
    (fullCompileConsLabel6AfterGuardBranch image target)

/-- The first two actual instructions at the compiled Cons entry are the
    stack-limit CMP and its following `JB +3`.  The second output remains the
    architectural conditional execution result; no branch outcome is assumed. -/
theorem fullCompile_loadBiosImage_consLabel6_cmp_guardBranch_steps
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Step (fullCompileConsLabel6State image target)
        (fullCompileConsLabel6AfterCmp image target) ∧
      ArchitectureCore.Step (fullCompileConsLabel6AfterCmp image target)
        (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
          (fullCompileConsLabel6AfterCmp image target)) := by
  have loader := loaderCorrect text image compiled
  obtain ⟨target,found,baseBound,code⟩ :=
    fullCompile_nativeConsGuardBranchCode compiled
  let initial := fullCompileConsLabel6State image target
  let afterCmp := fullCompileConsLabel6AfterCmp image target
  have loadedInitial : CodeBytesLoaded image initial := by
    intro i byte selected
    simpa [initial,fullCompileConsLabel6State,setIp] using
      loader.2.2.2.2.2.2.1 i byte selected
  have sixInitial : NativeConsGuardBranchLoaded image initial target :=
    nativeConsGuardBranchLoaded_of_code baseBound code loadedInitial
  have code4 : (image.code.drop
      (target-image.layout.codeStart)).take 4 =
      [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x26,
        BitVec.ofNat 8 0xfc,BitVec.ofNat 8 0xff] := by
    have selected := congrArg (List.take 4) code
    calc
      (image.code.drop (target-image.layout.codeStart)).take 4 =
          ((image.code.drop (target-image.layout.codeStart)).take 6).take 4 := by
            simp [List.take_take]
      _ = _ := by simpa using selected
  have fourInitial : NativeConsGuardLoaded image initial target :=
    nativeConsGuardLoaded_of_code found baseBound code4 loadedInitial
  have csInitial : initial.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [initial,fullCompileConsLabel6State,setIp] using loader.2.1
  have first : ArchitectureCore.Step initial afterCmp := by
    change ArchitectureCore.Step initial
      (RuntimeCore.execute false nativeConsCmpInstruction 4 initial)
    exact nativeCons_label6_cmp_step fourInitial csInitial rfl
  have sixAfter : NativeConsGuardBranchLoaded image afterCmp target := by
    intro i byte selected
    have old := sixInitial i byte selected
    simpa [afterCmp,fullCompileConsLabel6AfterCmp,
      nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setFlags] using old
  have csAfter : afterCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [afterCmp,fullCompileConsLabel6AfterCmp,
      nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setFlags] using csInitial
  have ipAfter : afterCmp.ip = BitVec.ofNat 16 (target+4) := by
    simp [afterCmp,fullCompileConsLabel6AfterCmp,initial,
      fullCompileConsLabel6State,nativeConsCmpInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,setIp,setFlags,BitVec.ofNat_add_ofNat]
  refine ⟨target,found,first,?_⟩
  exact nativeCons_label6_guardBranch_step sixAfter csAfter ipAfter

/-- On the successful stack-guard outcome, the loaded conditional branch
    falls through to the fixed `E9 +3` trampoline, whose actual step lands at
    the heap-limit comparison.  The theorem stops before choosing the
    heap-limit branch outcome. -/
theorem fullCompile_loadBiosImage_consLabel6_guardSuccess_to_heapCmp
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ((fullCompileConsLabel6AfterCmp image target).flags.carry = false →
        ArchitectureCore.Step (fullCompileConsLabel6AfterCmp image target)
          (fullCompileConsLabel6AfterGuardBranch image target) ∧
        ArchitectureCore.Step (fullCompileConsLabel6AfterGuardBranch image target)
          (fullCompileConsLabel6AfterGuardSkip image target) ∧
        (fullCompileConsLabel6AfterGuardSkip image target).ip =
          BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) ∧
        ArchitectureCore.Step (fullCompileConsLabel6AfterGuardSkip image target)
          (RuntimeCore.execute false nativeConsHeapCmpInstruction 4
            (fullCompileConsLabel6AfterGuardSkip image target))) := by
  have loader := loaderCorrect text image compiled
  obtain ⟨target,found,baseBound,guardCode⟩ :=
    fullCompile_nativeConsGuardBranchCode compiled
  obtain ⟨skipTarget,skipFound,skipBound,skipCode⟩ :=
    fullCompile_nativeConsGuardSkipCode compiled
  have skipSame : skipTarget = target := by
    rw [found] at skipFound
    exact (Except.ok.inj skipFound).symm
  subst skipTarget
  obtain ⟨heapTarget,heapFound,heapBound,heapCode⟩ :=
    fullCompile_nativeConsHeapCmpCode compiled
  have heapSame : heapTarget = target := by
    rw [found] at heapFound
    exact (Except.ok.inj heapFound).symm
  subst heapTarget
  refine ⟨target,found,?_⟩
  intro carry
  let initial := fullCompileConsLabel6State image target
  let afterCmp := fullCompileConsLabel6AfterCmp image target
  let afterBranch := fullCompileConsLabel6AfterGuardBranch image target
  let afterSkip := fullCompileConsLabel6AfterGuardSkip image target
  have loadedInitial : CodeBytesLoaded image initial := by
    intro i byte selected
    simpa [initial,fullCompileConsLabel6State,setIp] using
      loader.2.2.2.2.2.2.1 i byte selected
  have cmpMemory : afterCmp.memory = initial.memory := by
    simp [afterCmp,fullCompileConsLabel6AfterCmp,initial,
      nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setFlags]
  have cmpSegments : afterCmp.segments = initial.segments := by
    simp [afterCmp,fullCompileConsLabel6AfterCmp,initial,
      nativeConsCmpInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setFlags]
  have loadedCmp : CodeBytesLoaded image afterCmp := by
    intro i byte selected
    rw [cmpMemory]
    exact loadedInitial i byte selected
  have csInitial : initial.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simpa [initial,fullCompileConsLabel6State,setIp] using loader.2.1
  have csCmp : afterCmp.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [cmpSegments]
    exact csInitial
  have ipCmp : afterCmp.ip = BitVec.ofNat 16 (target+4) := by
    simp [afterCmp,fullCompileConsLabel6AfterCmp,initial,
      fullCompileConsLabel6State,nativeConsCmpInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,setIp,setFlags,BitVec.ofNat_add_ofNat]
  have guardLoaded := nativeConsGuardBranchLoaded_of_code
    baseBound guardCode loadedCmp
  have branchStep : ArchitectureCore.Step afterCmp afterBranch := by
    change ArchitectureCore.Step afterCmp
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 afterCmp)
    exact nativeCons_label6_guardBranch_step guardLoaded csCmp ipCmp
  have ipBranch : afterBranch.ip = BitVec.ofNat 16 (target+6) := by
    change (RuntimeCore.execute false nativeConsGuardBranchInstruction 2
      afterCmp).ip = _
    exact nativeCons_guardBranch_ip_of_not_carry ipCmp carry
  have loadedBranch : CodeBytesLoaded image afterBranch := by
    intro i byte selected
    change afterBranch.memory _ = byte
    rw [show afterBranch.memory = afterCmp.memory by
      exact nativeCons_guardBranch_memory afterCmp]
    exact loadedCmp i byte selected
  have csBranch : afterBranch.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterBranch.segments .cs = _
    rw [show afterBranch.segments = afterCmp.segments by
      exact nativeCons_guardBranch_segments afterCmp]
    exact csCmp
  have skipLoaded := nativeConsGuardSkipLoaded_of_code
    skipBound skipCode loadedBranch
  have skipStep : ArchitectureCore.Step afterBranch afterSkip := by
    change ArchitectureCore.Step afterBranch
      (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 afterBranch)
    exact nativeCons_guardSkip_step skipLoaded csBranch ipBranch
  have ipSkip : afterSkip.ip =
      BitVec.ofNat 16 (target+(Full.stackGuard.map Asm.size).sum) := by
    change (RuntimeCore.execute false nativeConsGuardSkipInstruction 3
      afterBranch).ip = _
    exact nativeCons_guardSkip_ip ipBranch
  have loadedSkip : CodeBytesLoaded image afterSkip := by
    intro i byte selected
    change afterSkip.memory _ = byte
    rw [show afterSkip.memory = afterBranch.memory by
      exact nativeCons_guardSkip_memory afterBranch]
    exact loadedBranch i byte selected
  have csSkip : afterSkip.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    change afterSkip.segments .cs = _
    rw [show afterSkip.segments = afterBranch.segments by
      exact nativeCons_guardSkip_segments afterBranch]
    exact csBranch
  have heapLoaded := nativeConsHeapCmpLoaded_of_code
    heapBound heapCode loadedSkip
  refine ⟨branchStep,skipStep,ipSkip,?_⟩
  exact nativeCons_label6_heapCmp_step heapLoaded csSkip ipSkip

def fullCompileConsLabel6HeapCmpState (image : Image) (target : Nat) : State :=
  setIp (loadBiosImage image) (BitVec.ofNat 16
    (target+(Full.stackGuard.map Asm.size).sum))

/-- Independent loaded-code certificate for the heap-limit comparison after
    the complete stack-guard encoding.  It deliberately does not claim that
    the preceding branch trampoline reaches this state. -/
theorem fullCompile_loadBiosImage_consLabel6_heapCmp_step
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∃ target, lookupLabel image.labels 6 = .ok target ∧
      ArchitectureCore.Step (fullCompileConsLabel6HeapCmpState image target)
        (RuntimeCore.execute false nativeConsHeapCmpInstruction 4
          (fullCompileConsLabel6HeapCmpState image target)) := by
  have loader := loaderCorrect text image compiled
  obtain ⟨target,found,baseBound,code⟩ :=
    fullCompile_nativeConsHeapCmpCode compiled
  refine ⟨target,found,?_⟩
  have loadedState : CodeBytesLoaded image
      (fullCompileConsLabel6HeapCmpState image target) := by
    intro i byte selected
    simpa [fullCompileConsLabel6HeapCmpState,setIp] using
      loader.2.2.2.2.2.2.1 i byte selected
  have csState :
      (fullCompileConsLabel6HeapCmpState image target).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
    simpa [fullCompileConsLabel6HeapCmpState,setIp] using loader.2.1
  exact nativeCons_label6_heapCmp_step
    (nativeConsHeapCmpLoaded_of_code baseBound code loadedState) csState rfl

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.buildNativeAssemblyBody_consHead
#print axioms SlispCompiler.Correctness.buildNativeAssembly_consHead
#print axioms SlispCompiler.Correctness.assemble_label_literal_bytes
#print axioms SlispCompiler.Correctness.assemble_split_label_lookup
#print axioms SlispCompiler.Correctness.assemble_label_two_literals_bytes
#print axioms SlispCompiler.Correctness.assemble_label_three_literals_bytes
#print axioms SlispCompiler.Correctness.assemble_label_four_literals_bytes
#print axioms SlispCompiler.Correctness.assemble_label_literal_branch_prefix
#print axioms SlispCompiler.Correctness.assemble_nativeCons_label6_bytes
#print axioms SlispCompiler.Correctness.compileImage_nativeConsCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeConsCode
#print axioms SlispCompiler.Correctness.nativeCons_label6_decode
#print axioms SlispCompiler.Correctness.nativeCons_label6_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeCons_label6_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_cmp_step
#print axioms SlispCompiler.Correctness.assemble_nativeCons_label6_guardBranch_bytes
#print axioms SlispCompiler.Correctness.assemble_branch_jump_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeConsGuardBranchCode
#print axioms SlispCompiler.Correctness.nativeCons_label6_guardBranch_decode
#print axioms SlispCompiler.Correctness.nativeCons_label6_guardBranch_step
#print axioms SlispCompiler.Correctness.nativeCons_guardBranch_flags
#print axioms SlispCompiler.Correctness.nativeCons_guardBranch_ip
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_cmp_guardBranch_steps
#print axioms SlispCompiler.Correctness.fullCompile_nativeConsHeapCmpCode
#print axioms SlispCompiler.Correctness.nativeCons_label6_heapCmp_decode
#print axioms SlispCompiler.Correctness.nativeCons_label6_heapCmp_step
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_heapCmp_step
#print axioms SlispCompiler.Correctness.buildNativeAssembly_consHeapRouteHead
#print axioms SlispCompiler.Correctness.assemble_nativeCons_heapBranch_bytes
#print axioms SlispCompiler.Correctness.fullCompile_nativeConsHeapBranchCode
#print axioms SlispCompiler.Correctness.nativeCons_heapCmp_carry
#print axioms SlispCompiler.Correctness.nativeCons_heapBranch_step
#print axioms SlispCompiler.Correctness.nativeCons_heapSkip_step
#print axioms SlispCompiler.Correctness.assemble_literal_jump_prefix
#print axioms SlispCompiler.Correctness.assemble_nativeCons_allocation_bytes
#print axioms SlispCompiler.Correctness.assemble_nativeCons_allocation_code
#print axioms SlispCompiler.Correctness.fullCompile_nativeConsAllocationCode
#print axioms SlispCompiler.Correctness.fullCompile_rawLabel246
#print axioms SlispCompiler.Correctness.nativeConsAllocationLoaded_of_code
#print axioms SlispCompiler.Correctness.nativeCons_allocationXchg_decode
#print axioms SlispCompiler.Correctness.nativeCons_allocationFirstStore_decode
#print axioms SlispCompiler.Correctness.nativeCons_allocationSecondStore_decode
#print axioms SlispCompiler.Correctness.nativeCons_allocationJump_decode
#print axioms SlispCompiler.Correctness.nativeCons_allocationXchg_step
#print axioms SlispCompiler.Correctness.nativeCons_allocationFirstStore_step
#print axioms SlispCompiler.Correctness.nativeCons_allocationSecondStore_step
#print axioms SlispCompiler.Correctness.nativeCons_allocationJump_step
#print axioms SlispCompiler.Correctness.nativeCons_allocationPrefix_eq_cons3
