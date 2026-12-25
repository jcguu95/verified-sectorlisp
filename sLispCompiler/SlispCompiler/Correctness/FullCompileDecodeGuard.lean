import SlispCompiler.Correctness.CompilerInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Successful full compilation retains the exact complete-code decoder guard.
   No legacy decoder proof job is restarted. Aided by Muse Spark and Codex. -/
theorem compileImage_fullDecode_guard_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (fun image =>
      Full.checkFullDecoded (image.code.length+1) (image.code.map BitVec.toNat)=.ok ()) := by
  simp only [Full.compileImage,resultSatisfies_bind,resultSatisfies_pure]
  simp only [resultSatisfies_iff]
  rintro _ _ _ _ _ _ _ _ _ _ asm _ ⟨code,labels⟩ _ _ _ decodedUnit checked _ _ _ _ _ _ _ _ ⟨runtime,symbolError⟩ _
  cases decodedUnit
  exact checked


theorem fullCompile_fullDecode_guard {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    Full.checkFullDecoded (image.code.length+1) (image.code.map BitVec.toNat)=.ok () := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases prepared : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [prepared] at compiled; cases compiled
  | ok source => rw [prepared] at compiled; exact resultSatisfies_of_eq_ok (output:=image) (compileImage_fullDecode_guard_satisfies source) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compileImage_fullDecode_guard_satisfies
#print axioms SlispCompiler.Correctness.fullCompile_fullDecode_guard
