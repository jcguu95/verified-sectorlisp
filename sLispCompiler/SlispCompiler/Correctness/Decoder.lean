import SlispCompiler.Correctness.Contract

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-! Soundness of the executable whole-stream decoder checks. -/

theorem checkDecoded_sound {fuel : Nat} {bytes : List Nat} {count : Nat}
    (checked : checkDecoded fuel bytes = .ok count) :
    RuntimeDecodeStream bytes := by
  induction fuel generalizing bytes count with
  | zero =>
      cases bytes with
      | nil => exact .nil
      | cons byte bytes => simp [checkDecoded] at checked
  | succ fuel ih =>
      cases bytes with
      | nil => exact .nil
      | cons byte bytes =>
          let input := byte :: bytes
          cases decoded : RuntimeCore.decode input with
          | none => simp [checkDecoded,decoded,input] at checked
          | some pair =>
              rcases pair with ⟨instruction,length⟩
              by_cases invalid : length = 0 ∨ length > input.length
              · have invalid' : length = 0 ∨ bytes.length + 1 < length := by
                  simpa [input] using invalid
                simp [checkDecoded,decoded,input,invalid'] at checked
                change Except.error (CompileError.invalid "invalid decoded length") =
                  Except.ok count at checked
                contradiction
              · have positive : 0 < length := Nat.pos_of_ne_zero fun zero =>
                  invalid (Or.inl zero)
                have bounded : length ≤ input.length := Nat.le_of_not_lt fun greater =>
                  invalid (Or.inr greater)
                have valid' : ¬(length = 0 ∨ bytes.length + 1 < length) := by
                  simpa [input] using invalid
                simp [checkDecoded,decoded,input,valid'] at checked
                cases recursive : checkDecoded fuel (input.drop length) with
                | error failure =>
                    have recursive' : checkDecoded fuel ((byte :: bytes).drop length) =
                        .error failure := by simpa [input] using recursive
                    simp [recursive'] at checked
                    change Except.error failure = Except.ok count at checked
                    contradiction
                | ok tailCount =>
                    exact .cons decoded positive bounded (ih recursive)

theorem checkFullDecoded_sound {fuel : Nat} {bytes : List Nat}
    (checked : Full.checkFullDecoded fuel bytes = .ok ()) :
    ArchitectureDecodeStream bytes := by
  induction fuel generalizing bytes with
  | zero =>
      cases bytes with
      | nil => exact .nil
      | cons byte bytes => simp [Full.checkFullDecoded] at checked
  | succ fuel ih =>
      cases bytes with
      | nil => exact .nil
      | cons byte bytes =>
          let input := byte :: bytes
          cases decoded : ArchitectureCore.decode input with
          | none => simp [Full.checkFullDecoded,decoded,input] at checked
          | some pair =>
              rcases pair with ⟨instruction,length⟩
              by_cases invalid : length = 0 ∨ length > input.length
              · have invalid' : length = 0 ∨ bytes.length + 1 < length := by
                  simpa [input] using invalid
                simp [Full.checkFullDecoded,decoded,input,invalid'] at checked
                change Except.error (CompileError.invalid "invalid full instruction length") =
                  Except.ok () at checked
                contradiction
              · have positive : 0 < length := Nat.pos_of_ne_zero fun zero =>
                  invalid (Or.inl zero)
                have bounded : length ≤ input.length := Nat.le_of_not_lt fun greater =>
                  invalid (Or.inr greater)
                have valid' : ¬(length = 0 ∨ bytes.length + 1 < length) := by
                  simpa [input] using invalid
                simp [Full.checkFullDecoded,decoded,input,valid'] at checked
                exact .cons decoded positive bounded (ih checked)

theorem assemblerDecoderCorrect : AssemblerDecoderCorrect := by
  intro layout items external labels bytes count assembled checked
  exact checkDecoded_sound checked

theorem fullDecoderCorrect : FullDecoderCorrect := by
  intro bytes checked
  exact checkFullDecoded_sound checked

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.checkDecoded_sound
#print axioms SlispCompiler.Correctness.checkFullDecoded_sound
#print axioms SlispCompiler.Correctness.assemblerDecoderCorrect
#print axioms SlispCompiler.Correctness.fullDecoderCorrect
