import SlispCompiler.Correctness.Contract

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-! Exact size accounting for successful assembler emission. -/

theorem encodeAsm_length {labels : List (Nat × Nat)} {offset : Nat}
    {item : Asm} {bytes : List Nat}
    (encoded : encodeAsm labels offset item = .ok bytes) :
    bytes.length = item.size := by
  cases item with
  | label id =>
      change Except.ok [] = Except.ok bytes at encoded
      injection encoded with same
      subst bytes
      rfl
  | bytes raw =>
      change Except.ok raw = Except.ok bytes at encoded
      injection encoded with same
      subst bytes
      rfl
  | jump id =>
      cases found : lookupLabel labels id with
      | error failure => simp [encodeAsm,found] at encoded
      | ok target =>
          simp [encodeAsm,found,relativeBytes,wordBytes] at encoded
          subst bytes
          rfl
  | call id =>
      cases found : lookupLabel labels id with
      | error failure => simp [encodeAsm,found] at encoded
      | ok target =>
          simp [encodeAsm,found,relativeBytes,wordBytes] at encoded
          subst bytes
          rfl
  | branch condition id =>
      cases found : lookupLabel labels id with
      | error failure => simp [encodeAsm,found] at encoded
      | ok target =>
          simp [encodeAsm,found,relativeBytes,wordBytes] at encoded
          subst bytes
          rfl

theorem foldPush_size (bytes : List Nat) (output : Array Byte) :
    (pushBytes output bytes).size =
      output.size + bytes.length := by
  unfold pushBytes
  induction bytes generalizing output with
  | nil => rfl
  | cons byte bytes ih =>
      simp only [List.foldl_cons,List.length_cons]
      rw [ih]
      simp
      omega

theorem assembleBytesFrom_size {labels : List (Nat × Nat)} {items : List Asm}
    {offset finalOffset : Nat} {output finalOutput : Array Byte}
    (assembled : assembleBytesFrom labels items offset output =
      .ok (finalOffset,finalOutput)) :
    finalOffset = offset + (items.map Asm.size).sum ∧
    finalOutput.size = output.size + (items.map Asm.size).sum := by
  induction items generalizing offset output with
  | nil =>
      simp [assembleBytesFrom] at assembled
      rcases assembled with ⟨rfl,rfl⟩
      simp
  | cons item items ih =>
      cases encoded : encodeAsm labels offset item with
      | error failure => simp [assembleBytesFrom,encoded] at assembled
      | ok bytes =>
          by_cases invalid : bytes.any (fun byte => byte > 255)
          · simp [assembleBytesFrom,encoded,invalid] at assembled
          · simp [assembleBytesFrom,encoded,invalid] at assembled
            have tail := ih assembled
            have emittedSize := encodeAsm_length encoded
            have pushedSize := foldPush_size bytes output
            constructor <;> simp only [List.map_cons,List.sum_cons] <;> omega

theorem assembleBytes_size {layout : Layout} {items : List Asm}
    {labels : List (Nat × Nat)} {offset : Nat} {output : Array Byte}
    (assembled : assembleBytes layout items labels = .ok (offset,output)) :
    offset = layout.codeStart + output.size := by
  have accounting := assembleBytesFrom_size assembled
  simp at accounting
  omega

/-- Every successful assembled byte list fits in the declared code region. -/
theorem assemble_code_bound {layout : Layout} {items : List Asm}
    {external labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items external = .ok (bytes,labels)) :
    layout.codeStart + bytes.length ≤ layout.codeLimit := by
  unfold assemble at assembled
  cases positioned : labelPositions layout.codeStart items with
  | error failure => simp [positioned] at assembled
  | ok own =>
      simp only [positioned] at assembled
      by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
      · simp [collision] at assembled
      · simp [collision] at assembled
        cases emitted : assembleBytes layout items (own ++ external) with
        | error failure => simp [emitted] at assembled
        | ok result =>
            rcases result with ⟨offset,output⟩
            simp [emitted] at assembled
            by_cases overflow : offset > layout.codeLimit
            · simp [overflow] at assembled
            · simp [overflow] at assembled
              have offsetSize := assembleBytes_size emitted
              rw [← assembled.1]
              simp
              omega

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.encodeAsm_length
#print axioms SlispCompiler.Correctness.assembleBytesFrom_size
#print axioms SlispCompiler.Correctness.assemble_code_bound
