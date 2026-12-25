import SlispCompiler.Correctness.FullImageGcCarCdrEventTransport
import SlispCompiler.Correctness.FullImageGcCdrChildCpuEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem FullImageGcRecursiveEventPost.cdr_cpu_event_entry
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {carBefore afterCar : InputControl.State Memory} {src h heap : Heap}
    {mark base initialNext nextCell carSteps fuel : Nat} {car carRoot cdr : Ptr}
    {carEvents : List RunControl.Event}
    (post : FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
      carBefore afterCar src h heap mark base initialNext nextCell carSteps car carRoot carEvents)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar.bus.machine.arch src heap mark base nextCell carRoot cdr)
    (budget : 16416+4*fuel+2 ≤ (afterCar.bus.machine.arch.regs .sp).toNat)
    (upper : (afterCar.bus.machine.arch.regs .sp).toNat+3 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform) :
    ∃ child events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary afterCar) events (.ordinary child) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 afterCar.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcCdrRawTransport image afterCar.bus.machine.arch child.bus.machine.arch src heap
        mark base nextCell carRoot cdr ∧
      FullImageGcRecursiveStackBudget fuel child.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet child child ∧
      child.bus.machine.arch = SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch ∧ child.inputs = afterCar.inputs := by
  have quiet := post.quiet
  obtain ⟨child,events,run,core,entry,data,childBudget,bx,si,direction,sp,segments,saved,callerWords,
    queue,cursor,world,inputs,owner,running,reset,boundary,idle,acknowledge,unlocked,noNmi,noTrap,noGrant,decision,arch⟩ :=
      fullCompile_gc_cdr_child_cpu_event_execution profiles haltProfile waitProfile compiled post.owned.post.runtimeWrites
        post.owned.post.nativeCode post.owned.dataBytes handoff.codeSegment handoff.entryIp post.owned.post.staged
        handoff.savedCdr handoff.rootBound handoff.markWord handoff.stackSegment handoff.bx handoff.si handoff.direction
        budget upper quiet.queue (quiet.cursor.trans handoff.entryIp) quiet.owner platform quiet.world quiet.running
        quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked
        quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  have transport : FullImageGcCdrRawTransport image afterCar.bus.machine.arch child.bus.machine.arch src heap
      mark base nextCell carRoot cdr := by
    rw [arch]
    exact post.owned.post.buildRawCdrTransport compiled handoff (by rw [← arch]; exact data)
  have childQuiet : FullImageGcRecursiveEventQuiet child child :=
    ⟨world,rfl,queue,cursor.trans entry.ip.symm,owner,running,(congrArg Inputs.reset inputs).trans quiet.noReset,
      reset,boundary,idle,acknowledge,unlocked,noNmi,(congrArg Inputs.intr inputs).trans quiet.noIntr,
      noTrap,noGrant,decision⟩
  exact ⟨child,events,run,core,transport,childBudget,childQuiet,arch,inputs⟩

end SlispCompiler.Correctness
