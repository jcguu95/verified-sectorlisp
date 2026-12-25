import SlispCompiler.Correctness.FullImageEvlisHeadMovEvents
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/-- AX changes from the actual CAR read; representation registers are retained. -/
theorem fullImage_evlis_head_mov_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImageEvlisHeadMovArch st) limit reserve environment :=
  pre.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
theorem fullImage_evlis_head_mov_caller_word (st : State) (offset : Word) :
    loadWord (fullImageEvlisHeadMovArch st) .ss offset=loadWord st .ss offset := rfl
end SlispCompiler.Correctness
