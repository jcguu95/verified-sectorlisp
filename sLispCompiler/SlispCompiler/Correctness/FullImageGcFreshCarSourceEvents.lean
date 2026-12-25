import SlispCompiler.Correctness.FullImageGcEventOwnedInterface
import SlispCompiler.Correctness.FullImageGcRecursiveFreshEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The given source copy exposes its exact predecessor-fuel subruns. The
actual eleven-step fresh prefix independently constructs the car entry and
its owned caller/store/dispatcher resources on the same event endpoint. -/
theorem fullImageGc_fresh_car_source_event_entry
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base nextCell fuel a returnIp : Nat} {car cdr : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (notOld : ¬ a < mark) (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h nextCell (.cell a) = some result)
    (agree : OldAgree src h base)
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell (.cell a) returnIp)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rp rq child events,
      copy src mark fuel h nextCell car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      result = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary child) ∧
      SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcRecursiveEntry image child.bus.machine.arch h mark base nextCell car 315 ∧
      child.bus.machine.arch.regs .bx = 2 ∧ child.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base ∧
      child.bus.machine.arch.flags.direction = false ∧ FullImageGcRecursiveStackBudget fuel child.bus.machine.arch ∧
      SectorLisp.X86.loadWord child.bus.machine.arch .ss (child.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      FullImageGcFreshPrefixFrame before.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet child child ∧ child.inputs = before.inputs := by
  obtain ⟨rp,rq,carRun,cdrRun,freshCell,nextFresh,resultEq⟩ :=
    copy_succ_fresh_decompose notOld source copyRun
  have sourceH : h a = some (car,cdr) := (agree a pre.rootBound).trans source
  obtain ⟨child,events,run,core,entry,data,childBx,childSi,childDirection,budget,sp,saved,parentReturn,
    callerWords,queue,cursor,world,inputs,owner,running,reset,boundary,idle,acknowledge,
    unlocked,noNmi,noTrap,noGrant,decision,frame⟩ :=
      pre.fresh_child_event_execution profiles haltProfile waitProfile compiled sourceH (by omega) bx si direction
        stackBudget quiet.queue (quiet.cursor.trans pre.ip) quiet.owner platform quiet.world quiet.running
        quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
        quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  have childQuiet : FullImageGcRecursiveEventQuiet child child := {
    world := world, inputs := rfl, queue := queue, cursor := cursor.trans entry.ip.symm
    owner := owner, running := running, noReset := (congrArg Inputs.reset inputs).trans quiet.noReset
    previousReset := reset, boundary := boundary, idle := idle, acknowledge := acknowledge
    unlocked := unlocked, noNmi := noNmi, noIntr := (congrArg Inputs.intr inputs).trans quiet.noIntr
    noTrap := noTrap, noGrant := noGrant, decision := decision }
  exact ⟨rp,rq,child,events,carRun,cdrRun,freshCell,nextFresh,resultEq,run,core,entry,
    childBx,childSi,childDirection,budget,saved,frame,childQuiet,inputs⟩

/-- The exact predecessor-fuel implementation constructs the first child
return. It is a well-founded induction hypothesis, not a supplied successful
machine history. Both traces refer to the actual CALL-created car entry. -/
theorem fullImageGc_fresh_car_owned_event_from_ih
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base nextCell fuel a returnIp : Nat} {car cdr : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (notOld : ¬ a < mark) (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h nextCell (.cell a) = some result)
    (sourceChildren : ∀ cell p q, src cell = some (p,q) →
      SectorLisp.X86.PtrInHeap base p ∧ SectorLisp.X86.PtrInHeap base q)
    (closed : OldClosed src mark) (agree : OldAgree src h base)
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell (.cell a) returnIp)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
    (heapRoom : result.next + 1 < 8192) (staticBound : image.initialHeap.size ≤ base)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before)
    (ih : FullImageGcMachineEventRefinesAt image environment profiles haltProfile waitProfile fuel) :
    ∃ rp rq child returned steps prefixEvents childEvents,
      copy src mark fuel h nextCell car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      result = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        (prefixEvents ++ childEvents) (.ordinary returned) ∧
      SectorLisp.X86.ArchitectureCore.Steps (11+steps) before.bus.machine.arch returned.bus.machine.arch ∧
      FullImageGcRecursiveEntry image child.bus.machine.arch h mark base nextCell car 315 ∧
      SectorLisp.X86.loadWord child.bus.machine.arch .ss (child.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      FullImageGcFreshPrefixFrame before.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        child returned src h rp.heap mark base nextCell rp.next steps car rp.root childEvents ∧ returned.inputs = before.inputs := by
  obtain ⟨rp,rq,child,prefixEvents,carRun,cdrRun,freshCell,nextFresh,resultEq,
    prefixRun,prefixCore,childEntry,childBx,childSi,childDirection,childBudget,saved,frame,childQuiet,childInputs⟩ :=
      fullImageGc_fresh_car_source_event_entry profiles haltProfile waitProfile compiled notOld source
        copyRun agree pre bx si direction stackBudget platform quiet
  have cdrLower := C.copy_next_mono cdrRun
  have carRoom : rp.next + 1 < 8192 := by
    have resultNext : result.next = rq.next+1 := by rw [resultEq]
    omega
  obtain ⟨returned,steps,childEvents,post⟩ := ih sourceChildren closed carRun agree childEntry
    childBx childSi childDirection childBudget carRoom staticBound platform childQuiet
  exact ⟨rp,rq,child,returned,steps,prefixEvents,childEvents,carRun,cdrRun,freshCell,nextFresh,resultEq,
    RunControl.steps_trans prefixRun post.execution,
    fullImageGcArchitectureCore_steps_trans prefixCore post.owned.post.trace,
    childEntry,saved,frame,post,post.quiet.inputs.trans childInputs⟩

end SlispCompiler.Correctness
