import SlispCompiler.Correctness.FullImageRetFreshEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageRetFreshReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRetFreshReturned profiles before).bus.machine.arch.flags
      (fullImageRetFreshReturned profiles before).bus.machine.pending
      (fullImageRetFreshReturned profiles before).bus.machine.recognition
      (fullImageRetFreshReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageRetFreshReturned,InputControl.afterInstruction,fullImageRetFreshRetired,
      ExecutionPhases.retire,fullImageRetFreshData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageRetFreshConsumed,fullImageGcRetDecoded,fullImageGcRetArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageRetFreshReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRetFreshReturned profiles before).bus
      (fullImageRetFreshReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageRetFreshReturned,InputControl.afterInstruction,
    fullImageRetFreshRetired,ExecutionPhases.retire,fullImageGcRetDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageRetFreshData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageRetFreshConsumed,unlocked] using noGrant

/-- The caller return slot contains455 as a concrete ABI input (normally
written by CALL); the actual RET read produces the fresh move entry.
Its nine-step witness retains the compacted heap and all byte views.
This does not assume a successful recursive collector event history. -/
theorem fullCompile_gc_return_move9_staged_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0xc3)
    (returnWord : fullImageGcStackWord before.bus.machine.arch = 455)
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
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (forward : before.bus.machine.arch.flags.direction = false)
    {h : Heap} {mark base count : Nat}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base (base+count))
    (closed : OldClosed h mark)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (es : before.bus.machine.arch.segments .es = 0x7c0)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (dx : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (stack : (before.bus.machine.arch.regs .sp).toNat + 5 < 32768)
    (initialBound : image.initialHeap.size ≤ mark) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4
        (SectorLisp.X86.execute .ret 1 before.bus.machine.arch)) ∧
      SectorLisp.X86.MachineHeap final.bus.machine.arch (C.compactHeap h mark base count) (mark+count) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageRetFreshReturned profiles before
  have retStep := fullImage_ret_fresh_event_step profiles haltProfile waitProfile fresh opcode owner
    platform coherent running noReset previousReset boundary idle noAcknowledge decision noGrant
  have retCore := fullImage_ret_fresh_returned_core profiles before next opcode
  have middleHeap : SectorLisp.X86.StagedHeap middle.bus.machine.arch h mark base (base+count) :=
    SectorLisp.X86.stagedHeap_frame heap rfl rfl rfl
  have middleRuntime : RuntimePatchesLoaded image middle.bus.machine.arch := runtime
  have middleCode : CodeBytesLoaded image middle.bus.machine.arch := code
  have middleData : DataBytesLoaded image middle.bus.machine.arch := data
  have entry : middle.bus.machine.arch.ip = 455 := returnWord
  have cursor : middle.bus.machine.prefetch.nextOffset = 455 := returnWord
  have grantMiddle := fullImageRetFreshReturned_noGrant profiles before unlocked noGrant
  have decisionMiddle := fullImageRetFreshReturned_decision profiles before noNmi noIntr noTrap
  have stackMiddle : (middle.bus.machine.arch.regs .sp).toNat+3 < 32768 := by
    change (before.bus.machine.arch.regs .sp+2).toNat+3 < 32768
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl]
    omega
  obtain ⟨final,events,trace,core,arch,represented,runtimeFinal,codeFinal,dataFinal,returned,
      savedEnvironment,outSp,outAx,coherentFinal,inputs,queue,finalCursor,quietFinal,moveFrame⟩ :=
    fullCompile_gc_move8_fresh_staged_event_refinement (before := middle)
      profiles haltProfile waitProfile compiled middleRuntime cs entry rfl cursor owner
      platform rfl rfl noReset previousReset boundary idle noAcknowledge decisionMiddle
      rfl grantMiddle noNmi noIntr noTrap forward middleHeap closed middleCode middleData
      es ss si dx stackMiddle initialBound
  have finalArch : final.bus.machine.arch = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4
      (SectorLisp.X86.execute .ret 1 before.bus.machine.arch)) := arch
  have returnSlot : SectorLisp.X86.loadWord middle.bus.machine.arch .ss
      (middle.bus.machine.arch.regs .sp+2) = SectorLisp.X86.loadWord before.bus.machine.arch .ss
      (before.bus.machine.arch.regs .sp+4) := by
    change SectorLisp.X86.loadWord before.bus.machine.arch .ss ((before.bus.machine.arch.regs .sp+2)+2) = _
    rw [BitVec.add_assoc]
    rfl
  have spFinal : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 := by
    rw [outSp]
    change (before.bus.machine.arch.regs .sp+2)+4 = _
    rw [BitVec.add_assoc]
    rfl
  exact ⟨final,_,RunControl.Steps.next retStep trace,.succ retCore core,finalArch,
    represented,runtimeFinal,codeFinal,dataFinal,returned.trans returnSlot,savedEnvironment,
    spFinal,outAx,coherentFinal,inputs,queue,finalCursor,
    { quietFinal with inputs := quietFinal.inputs.trans (show middle.inputs = before.inputs from rfl) }⟩

end SlispCompiler.Correctness
