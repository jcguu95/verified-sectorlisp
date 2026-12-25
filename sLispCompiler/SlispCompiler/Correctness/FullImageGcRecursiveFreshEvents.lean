import SlispCompiler.Correctness.FullImageGcRecursiveRouteEvents
import SlispCompiler.Correctness.FullImageGcFreshChildFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Source fresh-cell classification determines the real native route.
The SAME eight-step route and three-step PUSH/MOV/CALL witness reach the
source car's recursive entry, preserving the true parent return slot. -/
theorem FullImageGcRecursiveEntry.fresh_child_event_execution
    {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    {h : Heap} {mark base nextCell returnIp a fuel : Nat} {car cdr : Ptr}
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell (.cell a) returnIp)
    (source : h a = some (car,cdr)) (newCell : mark ≤ a)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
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
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEntry image final.bus.machine.arch h mark base nextCell car 315 ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .bx = 2 ∧ final.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base ∧
      final.bus.machine.arch.flags.direction = false ∧ FullImageGcRecursiveStackBudget fuel final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = BitVec.ofNat 16 returnIp ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 304 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      FullImageGcFreshPrefixFrame before.bus.machine.arch final.bus.machine.arch := by
  have capacity : base < 8192 := by have := pre.staged.capacity; have := pre.staged.lower; omega
  have test : ¬ (SectorLisp.X86.encodePtr (.cell a)).toNat < (SectorLisp.X86.encodeCell mark).toNat := by
    intro oldWord
    have old := (SectorLisp.X86.gc_unsigned_test capacity pre.staged.order pre.rootBound).1 oldWord
    change a < mark at old
    omega
  obtain ⟨target,oldTarget,freshTarget,middle,routeEvents,found,oldFound,freshFound,oldEq,freshEq,trace,core,staged,
    runtimeMiddle,codeMiddle,dataMiddle,regs,segments,middleDirection,sp,memory,world,inputs,queue,cursor,middleIp,
    carry,di,dx,sourceCarry,returnWord,callerWords,middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,
    middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision⟩ :=
      pre.event_routes profiles haltProfile waitProfile compiled fresh next owner platform coherent running noReset previousReset
        boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap stackBudget
  have ip308 : middle.bus.machine.arch.ip = BitVec.ofNat 16 308 := by
    simpa [test] using middleIp
  have core8 : SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch middle.bus.machine.arch := by
    simpa [test] using core
  have middleBudget : FullImageGcRecursiveStackBudget (fuel+1) middle.bus.machine.arch := by
    simpa only [FullImageGcRecursiveStackBudget,sp] using stackBudget
  have freshPre : FullImageGcRecursiveFreshPre image middle.bus.machine.arch h mark base nextCell a car cdr := by
    refine ⟨staged,runtimeMiddle,codeMiddle,dataMiddle,ip308,di,source,pre.rootBound,newCell,dx,
      (congrFun segments .cs).trans pre.codeSegment,(congrFun segments .ds).trans pre.dataSegment,
      (congrFun segments .ss).trans pre.stackSegment,(congrFun regs .bx).trans bx,
      (congrFun regs .si).trans si,middleDirection.trans direction,middleBudget.entryFloor,?_⟩
    rw [sp]
    exact pre.stackUpper
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  obtain ⟨final,childEvents,⟨childTrace,childCore,childEntry,childData,childBx,childSi,childDirection,childBudget,
    childSp,saved,childQueue,childCursor,childWorld,childInputs,childOwner,childRunning,childReset,childBoundary,
    childIdle,childAck,childUnlocked,childNmi,childTrap,childGrant,childDecision,childArch⟩,childCallers⟩ :=
      freshPre.child_event_execution_with_caller_words profiles haltProfile waitProfile compiled middleBudget
        queue (cursor.trans ip308) middleOwner platform world middleRunning reset middleReset middleBoundary middleIdle
        middleAck middleDecision middleUnlocked middleGrant middleNmi intr middleTrap
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-4 := by rw [childSp,sp]
  have finalCallers (caller : Word) (above : (before.bus.machine.arch.regs .sp).toNat ≤ caller.toNat)
      (below : caller.toNat+1 < 32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    rw [childCallers caller (by rw [sp]; exact above) below]
    simp only [SectorLisp.X86.loadWord,segments,memory]
  have parentReturn : SectorLisp.X86.loadWord final.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) =
      BitVec.ofNat 16 returnIp :=
    (finalCallers _ (Nat.le_refl _) pre.stackUpper).trans pre.returnAddress
  exact ⟨final,_,RunControl.steps_trans trace childTrace,fullImageGcArchitectureCore_steps_trans core8 childCore,
    childEntry,childData,childBx,childSi,childDirection,childBudget,finalSp,saved,parentReturn,finalCallers,
    childQueue,childCursor,childWorld,childInputs.trans inputs,childOwner,childRunning,childReset,childBoundary,
    childIdle,childAck,childUnlocked,childNmi,childTrap,childGrant,childDecision,
    fullImageGcFreshPrefix_frame_of_readonly childArch regs segments middleDirection memory⟩

end SlispCompiler.Correctness
