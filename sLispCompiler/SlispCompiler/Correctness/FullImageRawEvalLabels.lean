import SlispCompiler.Correctness.FullNativeDispatchJump

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

theorem assemble_raw_eval_labels {layout : Layout} {items : List Asm} {labels : List (Nat × Nat)} {bytes : List Byte}
    (assembled : assemble layout items
      ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
        (fun offset => (Full.rawLabel offset,offset)))=.ok (bytes,labels)) :
    lookupLabel labels (Full.rawLabel 468)=.ok 468 ∧ lookupLabel labels (Full.rawLabel 374)=.ok 374 := by
  constructor <;> apply assemble_external_lookup (assembled := assembled) <;> rfl

theorem compileImage_raw_eval_labels (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      lookupLabel image.labels (Full.rawLabel 468)=.ok 468 ∧ lookupLabel image.labels (Full.rawLabel 374)=.ok 374) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  grind (gen := 30) (splits := 30) (ematch := 20) only [→ assemble_raw_eval_labels]

theorem fullCompile_raw_eval_labels {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    lookupLabel image.labels (Full.rawLabel 468)=.ok 468 ∧ lookupLabel image.labels (Full.rawLabel 374)=.ok 374 := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled;contradiction
  | ok source => rw [prepared] at compiled;exact resultSatisfies_of_eq_ok (output := image) (compileImage_raw_eval_labels source) compiled

end SlispCompiler.Correctness
