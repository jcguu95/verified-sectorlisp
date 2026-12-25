import SlispCompiler.Correctness.FullImageReadCallBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
/-- Exact original GetList close-compare external label. Aided by Muse Spark and Codex. -/
theorem nativeRead_external291 :
    lookupLabel ([468,374,415,390,223,334,448,246,249,308,291,122,174,149].map
      (fun offset => (Full.rawLabel offset,offset))) (Full.rawLabel 291)=.ok 291 := by
  simp [lookupLabel,Full.rawLabel]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.nativeRead_external291
