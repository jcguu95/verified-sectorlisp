import SlispCompiler.Correctness.FullImageGcFuelEventInterface
import SectorLisp.X86.BiosExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/-- The exact-fuel recursive implementation obligation. Inputs are source
copy and concrete entry/environment/resources; successful child histories
are outputs to be constructed by predecessor-fuel induction. -/
def FullImageGcFuelMachineBiosEventRefinesAt (image : Image)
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
    FullImageGcRecursiveStackBudget fuel before.bus.machine.arch → result.next + 1 < 8192 →
    image.initialHeap.size ≤ base → environment.platform = OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before →
    ∃ final steps events,
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        before final src h result.heap mark base nextCell result.next steps root result.root events ∧
      SectorLisp.X86.BiosExecution steps before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      (∀ p : Address, SectorLisp.X86.GcOutside before.bus.machine.arch nextCell result.next fuel p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p)

/-- Shared all-fuel source/owned/BIOS contract, closed by the strict source-fuel
induction in FullImageGcFuelBiosEventInduction without any machine-history premise. -/
def FullImageGcFuelMachineBiosEventRefines (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (biosWorld : SectorLisp.X86.BiosWorld) : Prop :=
  ∀ fuel, FullImageGcFuelMachineBiosEventRefinesAt image environment profiles haltProfile waitProfile biosWorld fuel

/-- Silent CPU/BIOS segments compose without introducing observations. -/
theorem fullImageGc_bios_silent_trans {n m : Nat} {before middle final : SectorLisp.X86.State}
    {world : SectorLisp.X86.BiosWorld}
    (first : SectorLisp.X86.BiosExecution n before middle world world [])
    (last : SectorLisp.X86.BiosExecution m middle final world world []) :
    SectorLisp.X86.BiosExecution (n+m) before final world world [] := by
  simpa using SectorLisp.X86.bios_execution_append first last

end SlispCompiler.Correctness
