import SlispCompiler.Correctness.FullImageReturnReserveResources
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/-- Actual POP SI releases two bytes; the SI change does not replace a heap,
cache, namespace, environment or stack-room resource. -/
theorem FullImageCallPre.pop_si_restore {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment)
    (upper : (st.regs .sp).toNat+3<32768) :
    FullImageCallPre image semantic (execute (.pop .si) 1 st) limit (reserve+2) environment := by
  have returned : FullImageCallPre image semantic (execute .ret 1 st) limit (reserve+2) environment :=
    pre.return_control_restore rfl rfl rfl upper rfl
  exact returned.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
end SlispCompiler.Correctness
