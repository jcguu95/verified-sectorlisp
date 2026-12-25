import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageConsHeapTailContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The non-taken JA preserves the real queue; skip consumes its retainedE9
or refills afresh, then flushes. Both Core steps and all resource frames refer
to the SAME two-instruction event witness. -/
theorem fullCompile_cons_heap_tail2_cpu_event_execution {text : String} {image : Image} {target start : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (queue : before.bus.machine.prefetch.bytes = if start % 2 = 0 then [] else [0x77])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (start+4+(if start % 2 = 0 then 0 else 1)))
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (start+4))
    (notAbove : before.bus.machine.arch.flags.carry = true ∨ before.bus.machine.arch.flags.zero = true)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageConsHeapTailArch .skip (fullImageConsHeapTailArch .branch before.bus.machine.arch) ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.world = before.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (start+12) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (start+12) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧
      final.bus.machine.pending.nmi = false ∧ final.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext := by
  let middle := fullImageConsHeapTailReturned .branch profiles start before
  let final := fullImageConsHeapTailReturned .skip profiles start middle
  have branch := fullCompile_cons_heap_tail_event_step (before := before) .branch profiles haltProfile waitProfile
    compiled code cs found location queue next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have branchCore := fullCompile_cons_heap_tail_returned_cpu .branch profiles before compiled code cs found location entry
  obtain ⟨regsEquation,segmentsEquation,memoryEquation,flagsEquation,worldEquation,inputsEquation⟩ :=
    fullImageCons_heap_tail_returned_frame .branch profiles start before
  obtain ⟨ownerEquation,middleRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,middleUnlocked,nmiEquation⟩ :=
    fullImageCons_heap_tail_returned_control .branch profiles start before
  obtain ⟨middleQueue,middleCursor⟩ := fullImageCons_heap_branch_returned_queue profiles start before notAbove
  have middleIp := fullImageCons_heap_branch_returned_ip profiles start before entry notAbove
  have middleCode : CodeBytesLoaded image middle.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact code offset byte member
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment :=
    (congrFun segmentsEquation .cs).trans cs
  have middleNext : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (start+6+(if start % 2 = 0 then 0 else 1)) := by
    by_cases even : start % 2 = 0 <;> simpa [even,Nat.add_assoc] using middleCursor
  have middleReset : middle.inputs.reset = false := by rw [inputsEquation]; exact noReset
  have middleIntr : middle.inputs.intr = false := by rw [inputsEquation]; exact noIntr
  have middleTrap : middle.bus.machine.arch.flags.trap = false := (congrArg (fun flags => flags.trap) flagsEquation).trans noTrap
  have middleGrant := fullImageCons_heap_tail_returned_noGrant .branch profiles start before unlocked noGrant
  have middleDecision := fullImageCons_heap_tail_returned_decision .branch profiles start before noNmi noIntr noTrap
  have skip := fullCompile_cons_heap_tail_event_step (before := middle) .skip profiles haltProfile waitProfile
    compiled middleCode middleCs found location middleQueue middleNext (ownerEquation.trans owner) platform
    (worldEquation.trans memoryEquation.symm) middleRunning middleReset (resetEquation.trans previousReset)
    (boundaryEquation.trans boundary) (idleEquation.trans idle) (ackEquation.trans noAcknowledge) middleDecision
  have skipCore := fullCompile_cons_heap_tail_returned_cpu .skip profiles middle compiled middleCode middleCs found location middleIp
  obtain ⟨finalRegs,finalSegments,finalMemory,finalFlags,finalWorld,finalInputs⟩ :=
    fullImageCons_heap_tail_returned_frame .skip profiles start middle
  obtain ⟨finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi⟩ :=
    fullImageCons_heap_tail_returned_control .skip profiles start middle
  obtain ⟨finalQueue,finalCursor⟩ := fullImageCons_heap_skip_returned_queue profiles start middle
  have finalIp := fullImageCons_heap_skip_returned_ip profiles start middle middleIp
  have finalArch : final.bus.machine.arch = fullImageConsHeapTailArch .skip (fullImageConsHeapTailArch .branch before.bus.machine.arch) := by
    rw [fullImageCons_heap_tail_returned_arch,fullImageCons_heap_tail_returned_arch]
  have finalGrant := fullImageCons_heap_tail_returned_noGrant .skip profiles start middle middleUnlocked middleGrant
  have finalDecision := fullImageCons_heap_tail_returned_decision .skip profiles start middle (nmiEquation.trans noNmi) middleIntr middleTrap
  have finalReturn := (fullImageCons_heap_tail_returned_return_word .skip profiles start middle).trans
    (fullImageCons_heap_tail_returned_return_word .branch profiles start before)
  have finalCallers (offset : Word) := (fullImageCons_heap_tail_returned_stack_word .skip profiles start middle offset).trans
    (fullImageCons_heap_tail_returned_stack_word .branch profiles start before offset)
  exact ⟨final,_,RunControl.Steps.next branch (RunControl.Steps.next skip (.refl _)),
    .succ branchCore (.succ skipCore (.zero _)),finalArch,finalRegs.trans regsEquation,
    finalSegments.trans segmentsEquation,finalMemory.trans memoryEquation,finalFlags.trans flagsEquation,
    finalWorld.trans memoryEquation,finalInputs.trans inputsEquation,finalQueue,finalCursor.trans (by
      change middle.bus.machine.arch.ip+3+3 = BitVec.ofNat 16 (start+12)
      rw [middleIp,BitVec.add_assoc]
      exact (BitVec.ofNat_add_ofNat (start+6) 6).trans (congrArg (BitVec.ofNat 16) (by omega))),
    finalIp,finalReturn,finalCallers,finalOwner.trans (ownerEquation.trans owner),finalRunning,
    finalReset.trans (resetEquation.trans previousReset),finalBoundary.trans (boundaryEquation.trans boundary),
    finalIdle.trans (idleEquation.trans idle),finalAck.trans (ackEquation.trans noAcknowledge),finalUnlocked,
    finalNmi.trans (nmiEquation.trans noNmi),(congrArg (fun flags => flags.trap) finalFlags).trans middleTrap,
    finalGrant,finalDecision⟩

end SlispCompiler.Correctness
