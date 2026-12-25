import SlispCompiler.Correctness.FullImageEvconSourceSelectedLocalResourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconSourceSkipMovingKeyboardBiosEvents
import SectorLisp.AssemblyConcreteHeapInvariant
import SectorLisp.AssemblyConcreteNames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The original Evcon resource constructors use only their actual source child
firmware induction hypotheses. Aided by Muse Spark and Codex. -/
def FullImageEvconLocalResourceMovingKeyboardBiosGoal (image : Image) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (input output : AssemblyConcrete.RuntimeEvalState) (clauses localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (reserve : Nat)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) : Prop :=
  ∀ spareReserve (before : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
    FullImageCallPre image input before.bus.machine.arch limit (15904+reserve+spareReserve) localEnvironment →
    FullImageTeletypeStubLoaded before.bus.machine.arch → DataBytesLoaded image before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor →
    before.bus.machine.arch.ip=390 → (before.bus.machine.arch.regs .sp).toNat+3<32768 →
    before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses → SectorLisp.X86.PtrInHeap input.eval.data.next clauses →
    SectorLisp.X86.RuntimeRecursiveInvariant input → environment.platform=OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before → ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evcon SectorLisp.X86.readerMachineContext ⟨0,2⟩ input clauses localEnvironment output result observations ∧
      FullImageEvalSourceFirmwareReturn image output before final limit (15904+reserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor

end SlispCompiler.Correctness
