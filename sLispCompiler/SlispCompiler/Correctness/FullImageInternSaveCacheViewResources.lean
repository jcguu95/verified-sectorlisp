import SlispCompiler.Correctness.FullImageInternPreparationResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
/- Resource view commutes with actual PUSH CX; aided by Muse Spark and Codex. -/
theorem fullImage_intern_save_bp_view (before : State) (cache : Word) :
    internSave (setReg before .bp cache)=setReg (internSave before) .bp cache := by
  simp [internSave,execute,readOperand,setReg,setIp,storeWord,setMemory]
  congr 1
  funext reg
  cases reg <;> rfl

theorem fullImage_intern_save_cache_view_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {cache : Word} {limit reserve childReserve : Nat}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (setReg before .bp cache) limit reserve)
    (covered : 2+childReserve≤reserve) :
    FullImageExecutionPre image semantic (setReg (internSave before) .bp cache) limit childReserve := by
  rw [←fullImage_intern_save_bp_view]
  exact fullImage_intern_save_common compiled pre covered
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_save_bp_view
#print axioms SlispCompiler.Correctness.fullImage_intern_save_cache_view_resources
