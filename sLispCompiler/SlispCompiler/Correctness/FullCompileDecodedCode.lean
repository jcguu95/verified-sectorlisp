import SlispCompiler.Correctness.FullCompileDecodeGuard
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
/- New actual compiler-to-stream composition. The local guard induction follows
   the preserved Decoder.lean checkFullDecoded_sound proof, source SHA-256
   fda38f10e34b5c5fbd12da391b9fb01d3d2680628d10500a61555968d04bc83f.
   The old Decoder module/artifact/job is neither imported nor restarted;
   its missing original artifact remains separately unresolved.
   Aided by Muse Spark and Codex. -/
theorem compileImage_decoded_code {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    ArchitectureDecodeStream (image.code.map BitVec.toNat) := by
  have guard := resultSatisfies_of_eq_ok (output := image)
    (compileImage_fullDecode_guard_satisfies source) compiled
  have stream : ∀ (fuel : Nat) (bytes : List Nat),
      Full.checkFullDecoded fuel bytes = .ok () → ArchitectureDecodeStream bytes := by
    intro fuel bytes checked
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
                  exact .cons decoded positive bounded (ih (input.drop length) checked)
  exact stream (image.code.length + 1) (image.code.map BitVec.toNat) guard

theorem fullCompile_decoded_code {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ArchitectureDecodeStream (image.code.map BitVec.toNat) := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) = .ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled; cases compiled
  | ok source => rw [prepared] at compiled; exact compileImage_decoded_code compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compileImage_decoded_code
#print axioms SlispCompiler.Correctness.fullCompile_decoded_code
