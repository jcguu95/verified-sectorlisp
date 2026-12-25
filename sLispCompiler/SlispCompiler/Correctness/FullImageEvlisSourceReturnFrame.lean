import SlispCompiler.Correctness.FullImageAtomicEvlisDerivation
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/-- Shared Evlis return contract for source induction. Caller words include
saved parent roots; the result bound is indexed by the actual output heap. -/
structure FullImageEvlisSourceReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : InputControl.State Memory) (limit reserve : Nat) (environment value : Ptr) : Prop where
  common : FullImageCallPre image output final.bus.machine.arch limit reserve environment
  data : DataBytesLoaded image final.bus.machine.arch
  resultWord : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value
  resultBound : SectorLisp.X86.PtrInHeap output.eval.data.next value
  returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)
  returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2
  callerWords : ∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset
  quiet : FullImageGcRecursiveEventQuiet before final
end SlispCompiler.Correctness
