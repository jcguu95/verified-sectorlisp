import SlispCompiler.Correctness.FullImageInternAppendBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
/- Independent original resource bounds justify the actual ADD/CMP flags.
   No execution, flag, copy-result or successful-history premise.
   Aided by Muse Spark and Codex. -/
theorem validateFullLayout_symbol_limit {layout : Layout} {output : Unit}
    (checked : Full.validateFullLayout layout = .ok output) : layout.symbolLimit < 32768 := by
  unfold Full.validateFullLayout at checked
  split at checked
  · contradiction
  · rename_i valid
    simp at valid
    omega

theorem compileImage_symbol_limit_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image => image.layout.symbolLimit < 32768) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  intro u1 checked u2 h2 u3 h3 u4 h4 u5 h5 asm built pair assembled
  intro u6 h6 u7 h7 entry he exit hx heap hh stack hs runtime hr
  exact validateFullLayout_symbol_limit (layout := {source.layout with codeLimit := 65536}) checked

theorem fullCompile_symbol_limit {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : image.layout.symbolLimit < 32768 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source =>
    rw [prepared] at compiled
    have accepted := compileImage_symbol_limit_satisfies source
    exact resultSatisfies_of_eq_ok (post := fun (image : Image) => image.layout.symbolLimit < 32768) accepted compiled

theorem intern_append_add_no_carry (finish count limit : Nat) (old : Flags)
    (room : finish+count ≤ limit) (bounded : limit < 32768) :
    aluResult .add (BitVec.ofNat 16 finish) (BitVec.ofNat 16 count) =
        BitVec.ofNat 16 (finish+count) ∧
      conditionHolds (aluFlags .add (BitVec.ofNat 16 finish) (BitVec.ofNat 16 count) old) .below = false := by
  have first : finish < 65536 := by omega
  have second : count < 65536 := by omega
  refine ⟨BitVec.ofNat_add_ofNat finish count, ?_⟩
  simp [conditionHolds,aluFlags,BitVec.toNat_ofNat,Nat.mod_eq_of_lt first,
    Nat.mod_eq_of_lt second,show ¬65536 ≤ finish+count by omega]

theorem intern_append_cmp_not_above (finish count limit : Nat) (old : Flags)
    (room : finish+count ≤ limit) (bounded : limit < 32768) :
    conditionHolds (aluFlags .cmp (BitVec.ofNat 16 (finish+count))
      (BitVec.ofNat 16 limit) old) .above = false := by
  have sumBound : finish+count < 65536 := by omega
  have limitBound : limit < 65536 := by omega
  by_cases equal : finish+count=limit
  · rw [equal]
    simp [conditionHolds,aluFlags,aluResult]
  · have strict : finish+count < limit := by omega
    simp [conditionHolds,aluFlags,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sumBound,
      Nat.mod_eq_of_lt limitBound,strict]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.validateFullLayout_symbol_limit
#print axioms SlispCompiler.Correctness.intern_append_add_no_carry
#print axioms SlispCompiler.Correctness.intern_append_cmp_not_above

#print axioms SlispCompiler.Correctness.fullCompile_symbol_limit
