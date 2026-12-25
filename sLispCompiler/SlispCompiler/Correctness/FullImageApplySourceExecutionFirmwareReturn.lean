/- Actual Apply may overwrite DL; its GC continuation uses execution resources,
   while the original environment remains in caller stack RAM. Retain every
   result/data/firmware/caller obligation without an unrelated DX role.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplyReadSourceUniformOrdinaryReturn
import SlispCompiler.Correctness.FullImageGcPaddingPre
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144

theorem FullImageReturnedExecutionPre.at_smaller_reserve
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve smaller : Nat} (pre : FullImageReturnedExecutionPre image semantic machine limit reserve)
    (allowance : smaller≤reserve) : FullImageReturnedExecutionPre image semantic machine limit smaller := by
  refine ⟨pre.representation,⟨?_,pre.room.upper,?_,?_⟩,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,
    pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩
  · have := pre.room.lower;omega
  · have := pre.room.spare;omega
  · intro symbol car cdr found;have := pre.room.atomic symbol car cdr found;omega

theorem FullImageReturnedExecutionPre.to_smaller_execution
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve smaller : Nat} (pre : FullImageReturnedExecutionPre image semantic machine limit reserve)
    (allowance : smaller≤reserve) (upper : (machine.regs .sp).toNat+1<32768) :
    FullImageExecutionPre image semantic machine limit smaller :=
  (pre.at_smaller_reserve allowance).toExecutionPre upper

theorem FullImageExecutionPre.toGcPaddingPre
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} (pre : FullImageExecutionPre image semantic machine limit reserve) :
    FullImageGcPaddingPre image semantic machine limit reserve :=
  ⟨pre.representation,pre.room,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,
    pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩

structure FullImageApplySourceExecutionFirmwareReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : SectorLisp.Intel8086.InputControl.State Memory) (limit reserve : Nat) (result : Ptr) : Prop where
  resultWord : final.bus.machine.arch.regs .ax=encodePtr result
  resultBound : PtrInHeap output.eval.data.next result
  returnIP : final.bus.machine.arch.ip=loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)
  returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2
  common : FullImageExecutionPre image output final.bus.machine.arch limit reserve
  data : DataBytesLoaded image final.bus.machine.arch
  callerWords : ∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord final.bus.machine.arch .ss offset=loadWord before.bus.machine.arch .ss offset
  quiet : FullImageGcRecursiveEventQuiet before final
  firmware : FullImageTeletypeStubLoaded final.bus.machine.arch

theorem FullImageApplySourceExecutionFirmwareReturn.of_call
    {image : Image} {output : AssemblyConcrete.RuntimeEvalState} {before final : SectorLisp.Intel8086.InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment result : Ptr}
    (word : final.bus.machine.arch.regs .ax=encodePtr result) (bound : PtrInHeap output.eval.data.next result)
    (ip : final.bus.machine.arch.ip=loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp))
    (sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2)
    (common : FullImageCallPre image output final.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image final.bus.machine.arch)
    (words : ∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord final.bus.machine.arch .ss offset=loadWord before.bus.machine.arch .ss offset)
    (quiet : FullImageGcRecursiveEventQuiet before final) (firmware : FullImageTeletypeStubLoaded final.bus.machine.arch) :
    FullImageApplySourceExecutionFirmwareReturn image output before final limit reserve result :=
  ⟨word,bound,ip,sp,common.toExecutionPre,data,words,quiet,firmware⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageReturnedExecutionPre.at_smaller_reserve
#print axioms SlispCompiler.Correctness.FullImageReturnedExecutionPre.to_smaller_execution
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.toGcPaddingPre
#print axioms SlispCompiler.Correctness.FullImageApplySourceExecutionFirmwareReturn.of_call
