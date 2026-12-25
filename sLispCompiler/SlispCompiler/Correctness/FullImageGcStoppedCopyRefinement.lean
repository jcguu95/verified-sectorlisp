import SlispCompiler.Correctness.FullImageGcRecursiveStoppedEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A successful logical stopped copy retains heap/frontier/root. This is a
source-program result, not a successful machine-history premise. -/
theorem fullImageGc_copy_stopped_result {src h : Heap} {mark fuel nextCell : Nat} {root : Ptr} {result : CopyResult}
    (copyRun : copy src mark fuel h nextCell root = some result) (old : OldPtr mark root) :
    result = ⟨h,nextCell,root⟩ := by
  cases fuel with
  | zero => simp [copy] at copyRun
  | succ fuel =>
    cases root with
    | atom symbol => exact (Option.some.inj copyRun).symm
    | cell a =>
      simp only [OldPtr] at old
      simp only [copy,if_pos old] at copyRun
      exact (Option.some.inj copyRun).symm

/-- The same nine-step event/Core witness implements the given source copy
result, and retains all compiler/heap/return/quiet resources for composition. -/
theorem FullImageGcRecursiveEntry.stopped_copy_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    {h : Heap} {mark base nextCell returnIp : Nat} {root : Ptr}
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell root returnIp)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 304)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (old : OldPtr mark root)
    {fuel : Nat} (stackBudget : FullImageGcRecursiveStackBudget fuel before.bus.machine.arch)
    {src : Heap} {result : CopyResult} (copyRun : copy src mark fuel h nextCell root = some result) :
    ∃ final events,
      Collect src mark h root result.heap result.root ∧
      result = ⟨h,nextCell,root⟩ ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch result.heap mark base result.next ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr result.root ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → final.bus.machine.arch.regs reg = before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 returnIp ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext := by
  have identity := fullImageGc_copy_stopped_result copyRun old
  obtain ⟨final,events,execution⟩ := pre.stopped_event_execution profiles haltProfile waitProfile compiled fresh next owner
    platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap old stackBudget
  refine ⟨final,events,copy_collect copyRun,identity,?_⟩
  rw [identity]
  exact execution

end SlispCompiler.Correctness
