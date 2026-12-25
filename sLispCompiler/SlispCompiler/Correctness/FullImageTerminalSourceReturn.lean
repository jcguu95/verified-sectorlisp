import SlispCompiler.Correctness.FullImageTerminalCallPost
import SlispCompiler.Correctness.FullImageEvalSourceFirmwareReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/- Full source return frame at the actual outermost endpoint. The existing
   internal frame embeds without changing its result or execution facts.
   Aided by Muse Spark and Codex. -/
structure FullImageEvalSourceTerminalReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : InputControl.State Memory) (limit reserve : Nat) (localEnvironment result : Ptr) : Prop where
  resultWord : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result
  resultBound : SectorLisp.X86.PtrInHeap output.eval.data.next result
  returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)
  returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2
  common : FullImageTerminalCallPost image output final.bus.machine.arch limit reserve localEnvironment
  data : DataBytesLoaded image final.bus.machine.arch
  callerWords : ∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset
  quiet : FullImageGcRecursiveEventQuiet before final

structure FullImageEvalSourceTerminalFirmwareReturn (image : Image) (output : AssemblyConcrete.RuntimeEvalState)
    (before final : InputControl.State Memory) (limit reserve : Nat) (localEnvironment result : Ptr) : Prop
    extends FullImageEvalSourceTerminalReturn image output before final limit reserve localEnvironment result where
  firmware : FullImageTeletypeStubLoaded final.bus.machine.arch

theorem FullImageEvalSourceReturn.to_terminal {image : Image} {output : AssemblyConcrete.RuntimeEvalState}
    {before final : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    (returned : FullImageEvalSourceReturn image output before final limit reserve localEnvironment result) :
    FullImageEvalSourceTerminalReturn image output before final limit reserve localEnvironment result :=
  ⟨returned.resultWord,returned.resultBound,returned.returnIP,returned.returnSP,
    FullImageCallPre.to_terminal returned.common,returned.data,returned.callerWords,returned.quiet⟩

theorem FullImageEvalSourceFirmwareReturn.to_terminal {image : Image} {output : AssemblyConcrete.RuntimeEvalState}
    {before final : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    (returned : FullImageEvalSourceFirmwareReturn image output before final limit reserve localEnvironment result) :
    FullImageEvalSourceTerminalFirmwareReturn image output before final limit reserve localEnvironment result :=
  ⟨FullImageEvalSourceReturn.to_terminal returned.toFullImageEvalSourceReturn,returned.firmware⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageEvalSourceReturn.to_terminal
#print axioms SlispCompiler.Correctness.FullImageEvalSourceFirmwareReturn.to_terminal
