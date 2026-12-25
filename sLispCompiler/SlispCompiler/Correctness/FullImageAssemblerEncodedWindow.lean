import SlispCompiler.Correctness.FullImageNativeSourceCdrCompareProvenance
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
private theorem encodedWindow_pushBytes (output : Array Byte) (bytes : List Nat) :
    (pushBytes output bytes).toList =
      output.toList ++ bytes.map (BitVec.ofNat 8) := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => simp
  | cons byte bytes ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [ih]
    simp

private theorem encodedWindow_split {labels : List (Nat × Nat)}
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

private theorem encodedWindow_prefix {labels : List (Nat × Nat)}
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
        rw [equal,encodedWindow_pushBytes]
        simp [List.append_assoc]

/-- An actual checked encoded instruction emits its relocation-resolved bytes
at the size-accounted position. Aided by Muse Spark and Codex. -/
theorem assemble_encoded_occurrence_bytes {layout : Layout} {items before after : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte} {literal : List Nat} {instruction : Asm}
    (shape : items=before++instruction::after)
    (encoded : encodeAsm labels (layout.codeStart+(before.map Asm.size).sum) instruction=.ok literal)
    (assembled : assemble layout items external=.ok (bytes,labels)) :
    (bytes.drop ((before.map Asm.size).sum)).take literal.length=literal.map (BitVec.ofNat 8) := by
  subst items
  obtain ⟨own,positioned,labelsEq⟩ := assemblerLabelsCorrect assembled
  unfold assemble at assembled
  rw [positioned] at assembled
  dsimp at assembled
  by_cases collision : own.any (fun p => external.any (fun q => p.1==q.1))
  · rw [if_pos collision] at assembled;contradiction
  · rw [if_neg collision] at assembled
    cases emitted : assembleBytes layout (before++instruction::after) (own++external) with
    | error failure => rw [emitted] at assembled;contradiction
    | ok result =>
      rcases result with ⟨finalOffset,finalOutput⟩
      rw [emitted] at assembled
      dsimp at assembled
      by_cases overflow : finalOffset>layout.codeLimit
      · rw [if_pos overflow] at assembled;contradiction
      · rw [if_neg overflow] at assembled
        have bytesEq : bytes=finalOutput.toList := (congrArg Prod.fst (Except.ok.inj assembled)).symm
        unfold assembleBytes at emitted
        obtain ⟨beforeOffset,beforeOutput,beforeEmission,remaining⟩ := encodedWindow_split before (instruction::after) emitted
        have sizes := assembleBytesFrom_size beforeEmission
        have beforeLength : beforeOutput.toList.length=(before.map Asm.size).sum := by
          have h := sizes.2
          simpa using h
        have beforeOffsetEq : beforeOffset=layout.codeStart+(before.map Asm.size).sum := sizes.1
        have actualEncoded : encodeAsm (own++external) beforeOffset instruction=.ok literal := by
          rw [beforeOffsetEq,←labelsEq];exact encoded
        have remainingEncoded := remaining
        simp only [assembleBytesFrom,actualEncoded] at remainingEncoded
        change (if literal.any (fun byte => byte>255) then .error (.invalid "non-byte instruction encoding")
          else assembleBytesFrom (own++external) after (beforeOffset+instruction.size) (pushBytes beforeOutput literal))=
          .ok (finalOffset,finalOutput) at remainingEncoded
        by_cases invalid : literal.any (fun byte => byte>255)=true
        · rw [if_pos invalid] at remainingEncoded;contradiction
        · rw [if_neg invalid] at remainingEncoded
          obtain ⟨suffix,finalEq⟩ := encodedWindow_prefix remainingEncoded
          rw [bytesEq,finalEq,encodedWindow_pushBytes,←beforeLength]
          simp [List.append_assoc]
end SlispCompiler.Correctness
