import SlispCompiler.Correctness.FullNativeEntry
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
  obtain ⟨target,found,bound,prefix6,_heap⟩ :=
    assemble_nativeCons_label6_guardBranch_bytes built assembled
  refine ⟨target,found,bound,?_⟩
  have selected := congrArg (List.take 4) prefix6
  calc
    (bytes.drop (target-layout.codeStart)).take 4 =
        ((bytes.drop (target-layout.codeStart)).take 6).take 4 := by
          simp [List.take_take]
    _ = _ := by simpa using selected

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
#print axioms SlispCompiler.Correctness.assemble_nativeCons_label6_bytes
#print axioms SlispCompiler.Correctness.compileImage_nativeConsCode
#print axioms SlispCompiler.Correctness.fullCompile_nativeConsCode
#print axioms SlispCompiler.Correctness.nativeCons_label6_decode
#print axioms SlispCompiler.Correctness.nativeCons_label6_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_nativeCons_label6_cmp_step
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_consLabel6_cmp_step
#print axioms SlispCompiler.Correctness.assemble_nativeCons_label6_guardBranch_bytes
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
