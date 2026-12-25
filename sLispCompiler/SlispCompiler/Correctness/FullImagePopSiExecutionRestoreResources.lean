import SlispCompiler.Correctness.FullImageExecutionReturnReserveResources
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/-- Actual POP SI releases two bytes; the SI change does not replace a heap,
cache, namespace, environment or stack-room resource. -/
theorem FullImageExecutionPre.pop_si_restore {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic st limit reserve)
    (upper : (st.regs .sp).toNat+3<32768) :
    FullImageExecutionPre image semantic (execute (.pop .si) 1 st) limit (reserve+2) := by
  have returned : FullImageExecutionPre image semantic (execute .ret 1 st) limit (reserve+2) :=
    pre.return_control_restore rfl rfl rfl upper rfl
  exact returned.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl
end SlispCompiler.Correctness
