import SlispCompiler.Correctness.FullImageGcFreshCarSourceEvents
import SlispCompiler.Correctness.FullImageGcCdrChildEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A returned quiet dispatcher can itself serve as the next concrete entry. -/
theorem FullImageGcRecursiveEventQuiet.self {before final : InputControl.State Memory}
    (quiet : FullImageGcRecursiveEventQuiet before final) : FullImageGcRecursiveEventQuiet final final :=
  ⟨quiet.world,rfl,quiet.queue,quiet.cursor,quiet.owner,quiet.running,quiet.noReset,
    quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,quiet.unlocked,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,quiet.noGrant,quiet.decision⟩

/-- The actual car return and caller frame derive the saved cdr, source heap
agreement, raw315 ABI and stack budget needed by the next PUSH/CALL. -/
theorem FullImageGcRecursiveEventPost.carCdrResources
    {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile}
    {waitProfile : InputControl.WaitResumeProfile}
    {before child afterCar : InputControl.State Memory} {src h : Heap}
    {mark base initialNext fuel carSteps returnIp : Nat} {car cdr parentRoot : Ptr}
    {rp : CopyResult} {events : List RunControl.Event}
    (carRun : copy src mark fuel h initialNext car = some rp)
    (post : FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
      child afterCar src h rp.heap mark base initialNext rp.next carSteps car rp.root events)
    (parent : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base initialNext parentRoot returnIp)
    (entry : FullImageGcRecursiveEntry image child.bus.machine.arch h mark base initialNext car 315)
    (frame : FullImageGcFreshPrefixFrame before.bus.machine.arch child.bus.machine.arch)
    (sourceChildren : ∀ cell p q, src cell = some (p,q) →
      SectorLisp.X86.PtrInHeap base p ∧ SectorLisp.X86.PtrInHeap base q)
    (closed : OldClosed src mark) (agree : OldAgree src h base)
    (cdrBound : SectorLisp.X86.PtrInHeap base cdr)
    (savedCdr : SectorLisp.X86.loadWord child.bus.machine.arch .ss
      (child.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (budget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch) :
    FullImageGcCarCdrRawHandoff image afterCar.bus.machine.arch src rp.heap mark base rp.next rp.root cdr ∧
    16416+4*fuel+2 ≤ (afterCar.bus.machine.arch.regs .sp).toNat ∧
    (afterCar.bus.machine.arch.regs .sp).toNat+3 < 32768 ∧
    afterCar.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 := by
  have floor : 16420+4*fuel ≤ (before.bus.machine.arch.regs .sp).toNat := by
    unfold FullImageGcRecursiveStackBudget at budget; omega
  have childNat : (child.bus.machine.arch.regs .sp).toNat = (before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [frame.sp]
    exact SectorLisp.X86.word_decrement_toNat _ 4 (by omega)
  have childUpper : (child.bus.machine.arch.regs .sp).toNat+5 < 32768 := by
    rw [childNat]; have := parent.stackUpper; omega
  have afterNat : (afterCar.bus.machine.arch.regs .sp).toNat = (child.bus.machine.arch.regs .sp).toNat+2 := by
    rw [post.owned.post.sp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 from by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have handoff := post.owned.post.toRawCarCdrHandoff carRun entry sourceChildren closed agree cdrBound savedCdr
    ((frame.registers .bx (by decide) (by decide)).trans bx)
    ((frame.registers .si (by decide) (by decide)).trans si)
    (frame.direction.trans direction) childUpper
  refine ⟨handoff,?_,?_,?_⟩
  · rw [afterNat,childNat]; omega
  · rw [afterNat]; omega
  · rw [post.owned.post.sp,frame.sp]
    change before.bus.machine.arch.regs .sp-(4 : Word)+2 = before.bus.machine.arch.regs .sp-2
    rw [show (4 : Word) = (2 : Word)+2 by decide,← BitVec.sub_sub,BitVec.sub_add_cancel]

/-- Actual POP315/PUSH316/CALL317 shares its endpoint with the existing
representation-free cdr transport, preserving the mapped car stack word.
The concrete three-step event construction supplies every execution fact. -/
theorem FullImageGcRecursiveEventPost.cdr_event_entry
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
      SectorLisp.X86.ArchitectureCore.Steps 3 afterCar.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcCdrRawTransport image afterCar.bus.machine.arch child.bus.machine.arch src heap
        mark base nextCell carRoot cdr ∧
      FullImageGcRecursiveStackBudget fuel child.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet child child ∧
      child.bus.machine.arch = SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch ∧ child.inputs = afterCar.inputs := by
  have quiet := post.quiet
  obtain ⟨child,events,run,core,entry,data,childBudget,bx,si,direction,sp,segments,saved,callerWords,
    queue,cursor,world,inputs,owner,running,reset,boundary,idle,acknowledge,unlocked,noNmi,noTrap,noGrant,decision,arch⟩ :=
      fullCompile_gc_cdr_child_event_execution profiles haltProfile waitProfile compiled post.owned.post.runtimeWrites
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
