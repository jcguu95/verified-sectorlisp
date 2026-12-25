import SlispCompiler.Correctness.FullImageInternAppendResources
import SlispCompiler.Correctness.FullImageExecutionReturnReserveResources
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- POP AX restores the atom and exposes the saved heap frontier at new SP.
Aided by Muse Spark and Codex. -/
theorem FullImageInternAppendResources.pop_ax_restore {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {frontier atom : Word} {limit reserve : Nat}
    (pre : FullImageInternAppendResources image semantic before frontier atom limit reserve)
    (upper : (before.regs .sp).toNat+3<32768) :
    FullImageInternSearchResources image semantic (execute (.pop .ax) 1 before) frontier limit (reserve+2) ∧
    (execute (.pop .ax) 1 before).regs .ax=atom := by
  have returned : FullImageExecutionPre image semantic (execute .ret 1 (setReg before .cx frontier)) limit (reserve+2) :=
    pre.projection.return_control_restore rfl rfl rfl upper rfl
  have projected : FullImageExecutionPre image semantic (setReg (execute (.pop .ax) 1 before) .cx frontier) limit (reserve+2) :=
    returned.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl
  refine ⟨⟨projected,?_⟩,?_⟩
  · change loadWord before .ss (before.regs .sp+2)=frontier
    exact pre.savedFrontier
  · change loadWord before .ss (before.regs .sp)=atom
    exact pre.savedAtom
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageInternAppendResources.pop_ax_restore
