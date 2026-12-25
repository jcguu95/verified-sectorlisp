/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcStoppedCopyBiosEvents
import SlispCompiler.Correctness.FullImageGcRecursiveTightEventPost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The logical stopped copy and the actual nine-step event construction yield
all recursive owned resources on the same returned state. Arbitrary outside
bytes and nonwritten registers follow from the concrete read-only execution. -/
theorem FullImageGcRecursiveEntry.stopped_tight_fuel_bios_event_post {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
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
    {src : Heap} {result : CopyResult} (copyRun : copy src mark fuel h nextCell root = some result)
    (heapRoom : result.next < 8192) :
    ∃ final events,
      FullImageGcRecursiveTightEventPost image environment profiles haltProfile waitProfile
        before final src h result.heap mark base nextCell result.next 9 root result.root events ∧
      SectorLisp.X86.BiosExecution 9 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧ final.bus.machine.arch.memory = before.bus.machine.arch.memory := by
  obtain ⟨final,events,collect,identity,run,core,bios,staged,runtime,code,data,
    ax,di,sp,registers,segments,direction,memory,world,inputs,ip,queue,cursor,callerWords,
    finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,
    finalNmi,finalTrap,finalGrant,finalDecision⟩ :=
      pre.stopped_copy_bios_event_refinement biosWorld profiles haltProfile waitProfile compiled fresh next owner
        platform coherent running noReset previousReset boundary idle noAcknowledge decision
        unlocked noGrant noNmi noIntr noTrap old stackBudget copyRun
  have nextLower : nextCell ≤ result.next := by rw [identity]; exact Nat.le_refl _
  have oldResult : OldPtr mark result.root := by simpa only [identity] using old
  have owned : FullImageGcRecursiveTightOwnedPost image before.bus.machine.arch final.bus.machine.arch
      result.heap mark base nextCell result.next 9 result.root := {
    post := {
      trace := core, nextLower := nextLower, staged := staged, runtimeWrites := runtime, nativeCode := code
      rootWord := ax.trans (SectorLisp.X86.encodeGcPtr_old oldResult).symm
      sp := sp, returned := ip.trans pre.returnAddress.symm
      registers := fun reg notAx notDi notSp _ => registers reg notAx notDi notSp
      segments := segments, direction := direction
      outsideBytes := fun address _ => congrFun memory address }
    dataBytes := data, entryStackFloor := stackBudget.entryFloor, heapRoom := heapRoom }
  have quiet : FullImageGcRecursiveEventQuiet before final := {
    world := world, inputs := inputs, queue := queue, cursor := cursor, owner := finalOwner
    running := finalRunning, noReset := (congrArg Inputs.reset inputs).trans noReset
    previousReset := finalReset, boundary := finalBoundary, idle := finalIdle, acknowledge := finalAck
    unlocked := finalUnlocked, noNmi := finalNmi, noIntr := (congrArg Inputs.intr inputs).trans noIntr
    noTrap := finalTrap, noGrant := finalGrant, decision := finalDecision }
  exact ⟨final,events,⟨run,owned,collect,quiet⟩,bios,memory⟩

end SlispCompiler.Correctness
