import SlispCompiler.Correctness.FullImageGcStoppedOwnedEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The exact-fuel recursive implementation obligation. Inputs are source
copy and concrete entry/environment/resources; successful child histories
are outputs to be constructed by predecessor-fuel induction. -/
def FullImageGcMachineEventRefinesAt (image : Image)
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
        before final src h result.heap mark base nextCell result.next steps root result.root events

/-- The entire source/event induction remains to be established for all fuel;
this declaration supplies its common contract without admitting a proof. -/
def FullImageGcMachineEventRefines (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ fuel, FullImageGcMachineEventRefinesAt image environment profiles haltProfile waitProfile fuel

/-- Every stopped leaf meets the exact-fuel event-owned contract, using the
actual native route, XCHG249 and RET250. No recursive execution is an input. -/
theorem FullImageGcRecursiveEntry.stopped_owned_event_from_quiet
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base nextCell fuel returnIp : Nat} {root : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell root returnIp)
    (copyRun : copy src mark fuel h nextCell root = some result) (old : OldPtr mark root)
    (stackBudget : FullImageGcRecursiveStackBudget fuel before.bus.machine.arch)
    (heapRoom : result.next + 1 < 8192) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        before final src h result.heap mark base nextCell result.next 9 root result.root events :=
  pre.stopped_owned_event_post profiles haltProfile waitProfile compiled quiet.queue
    (quiet.cursor.trans pre.ip) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked
    quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap old stackBudget copyRun heapRoom

end SlispCompiler.Correctness
