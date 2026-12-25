/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcFreshCarSourceBiosEvents
import SlispCompiler.Correctness.FullImageGcFuelBiosEventInterface

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The exact predecessor-fuel implementation constructs the first child
return. It is a well-founded induction hypothesis, not a supplied successful
machine history. Both traces refer to the actual CALL-created car entry. -/
theorem fullImageGc_fresh_car_tight_fuel_owned_bios_event_from_ih
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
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
    (heapRoom : result.next < 8192) (staticBound : image.initialHeap.size ≤ base)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before)
    (ih : FullImageGcFuelMachineBiosEventRefinesAt image environment profiles haltProfile waitProfile biosWorld fuel) :
    ∃ rp rq child returned steps prefixEvents childEvents,
      copy src mark fuel h nextCell car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      result = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        (prefixEvents ++ childEvents) (.ordinary returned) ∧
      SectorLisp.X86.ArchitectureCore.Steps (11+steps) before.bus.machine.arch returned.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (11+steps) before.bus.machine.arch returned.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageGcRecursiveEntry image child.bus.machine.arch h mark base nextCell car 315 ∧
      SectorLisp.X86.loadWord child.bus.machine.arch .ss (child.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      FullImageGcFreshPrefixFrame before.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
        child returned src h rp.heap mark base nextCell rp.next steps car rp.root childEvents ∧ returned.inputs = before.inputs ∧
      (∀ p : Address, SectorLisp.X86.GcOutside child.bus.machine.arch nextCell rp.next fuel p →
        returned.bus.machine.arch.memory p = child.bus.machine.arch.memory p) := by
  obtain ⟨rp,rq,child,prefixEvents,carRun,cdrRun,freshCell,nextFresh,resultEq,
    prefixRun,prefixCore,prefixBios,childEntry,childBx,childSi,childDirection,childBudget,saved,frame,childQuiet,childInputs⟩ :=
      fullImageGc_fresh_car_source_bios_event_entry biosWorld profiles haltProfile waitProfile compiled notOld source
        copyRun agree pre bx si direction stackBudget platform quiet
  have cdrLower := C.copy_next_mono cdrRun
  have carRoom : rp.next + 1 < 8192 := by
    have resultNext : result.next = rq.next+1 := by rw [resultEq]
    omega
  obtain ⟨returned,steps,childEvents,post,childBios,fuelFrame⟩ := ih sourceChildren closed carRun agree childEntry
    childBx childSi childDirection childBudget carRoom staticBound platform childQuiet
  exact ⟨rp,rq,child,returned,steps,prefixEvents,childEvents,carRun,cdrRun,freshCell,nextFresh,resultEq,
    RunControl.steps_trans prefixRun post.execution,
    fullImageGcArchitectureCore_steps_trans prefixCore post.owned.post.trace,
    fullImageGc_bios_silent_trans prefixBios childBios,
    childEntry,saved,frame,post,post.quiet.inputs.trans childInputs,fuelFrame⟩

end SlispCompiler.Correctness
