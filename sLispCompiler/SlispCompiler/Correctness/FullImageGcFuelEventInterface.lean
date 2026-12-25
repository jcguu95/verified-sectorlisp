import SlispCompiler.Correctness.FullImageGcEventOwnedInterface

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/-- The exact-fuel recursive implementation obligation. Inputs are source
copy and concrete entry/environment/resources; successful child histories
are outputs to be constructed by predecessor-fuel induction. -/
def FullImageGcFuelMachineEventRefinesAt (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (fuel : Nat) : Prop :=
  ∀ {src h : Heap} {mark base nextCell : Nat} {root : Ptr} {result : CopyResult}
    {before : InputControl.State Memory} {returnIp : Nat},
    (∀ cell car cdr, src cell = some (car,cdr) → SectorLisp.X86.PtrInHeap base car ∧ SectorLisp.X86.PtrInHeap base cdr) →
    OldClosed src mark → copy src mark fuel h nextCell root = some result → OldAgree src h base →
    FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell root returnIp →
    before.bus.machine.arch.regs .bx = 2 → before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base →
    before.bus.machine.arch.flags.direction = false →
    FullImageGcRecursiveStackBudget fuel before.bus.machine.arch → result.next + 1 < 8192 →
    image.initialHeap.size ≤ base → environment.platform = OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before →
    ∃ final steps events,
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        before final src h result.heap mark base nextCell result.next steps root result.root events ∧
      (∀ p : Address, SectorLisp.X86.GcOutside before.bus.machine.arch nextCell result.next fuel p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p)

/-- The entire source/event induction remains to be established for all fuel;
this declaration supplies its common contract without admitting a proof. -/
def FullImageGcFuelMachineEventRefines (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ fuel, FullImageGcFuelMachineEventRefinesAt image environment profiles haltProfile waitProfile fuel

end SlispCompiler.Correctness
