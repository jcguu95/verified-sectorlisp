/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcRecursiveTightEventPost
import SectorLisp.X86.BiosExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/-- The exact-fuel recursive implementation obligation. Inputs are source
copy and concrete entry/environment/resources; successful child histories
are outputs to be constructed by predecessor-fuel induction. -/
def FullImageGcFuelMachineTightBiosEventRefinesAt (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (biosWorld : SectorLisp.X86.BiosWorld) (fuel : Nat) : Prop :=
  ∀ {src h : Heap} {mark base nextCell : Nat} {root : Ptr} {result : CopyResult}
    {before : InputControl.State Memory} {returnIp : Nat},
    (∀ cell car cdr, src cell = some (car,cdr) → SectorLisp.X86.PtrInHeap base car ∧ SectorLisp.X86.PtrInHeap base cdr) →
    OldClosed src mark → copy src mark fuel h nextCell root = some result → OldAgree src h base →
    FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell root returnIp →
    before.bus.machine.arch.regs .bx = 2 → before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base →
    before.bus.machine.arch.flags.direction = false →
    FullImageGcRecursiveStackBudget fuel before.bus.machine.arch → result.next < 8192 →
    image.initialHeap.size ≤ base → environment.platform = OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before →
    ∃ final steps events,
      FullImageGcRecursiveTightEventPost image environment profiles haltProfile waitProfile
        before final src h result.heap mark base nextCell result.next steps root result.root events ∧
      SectorLisp.X86.BiosExecution steps before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      (∀ p : Address, SectorLisp.X86.GcOutside before.bus.machine.arch nextCell result.next fuel p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p)

/-- Shared all-fuel source/owned/BIOS contract, closed by the strict source-fuel
induction in FullImageGcFuelBiosEventInduction without any machine-history premise. -/
def FullImageGcFuelMachineTightBiosEventRefines (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (biosWorld : SectorLisp.X86.BiosWorld) : Prop :=
  ∀ fuel, FullImageGcFuelMachineTightBiosEventRefinesAt image environment profiles haltProfile waitProfile biosWorld fuel


end SlispCompiler.Correctness
