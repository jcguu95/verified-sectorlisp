import SlispCompiler.Correctness.FullImageEvalAtomSourceBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/-- Open source induction obligation, quantified over all actual child entries.
It chooses no successful endpoint or trace in advance. General mutual Eval
must still discharge this contract; the dynamic QUOTE theorem does so below
for its explicit source branch. BIOS worlds and observations are unrestricted. -/
def FullImageEvalSourceBiosImplementation (image : Image)
    (semantic output : AssemblyConcrete.RuntimeEvalState) (head localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (limit reserve : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ child : InputControl.State Memory,
    FullImageCallPre image semantic child.bus.machine.arch limit reserve localEnvironment →
    DataBytesLoaded image child.bus.machine.arch → child.bus.machine.arch.ip=409 →
    15904≤reserve → SectorLisp.X86.PtrInHeap semantic.eval.data.next head →
    child.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head →
    (child.bus.machine.arch.regs .sp).toNat+3<32768 →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet child child →
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary child) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count child.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count child.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      FullImageEvalSourceReturn image output child final limit reserve localEnvironment result
end SlispCompiler.Correctness
