import SlispCompiler.Correctness.FullImageGcMoveEventFrame
import SlispCompiler.Correctness.FullImageGcMoveFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The natural empty-queue control-transfer entry executes its actual odd
byte fetch and aligned word fetch. All later steps share this same witness. -/
theorem fullCompile_gc_prep3_fresh_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 455) (owner : before.bus.machine.busOwner = .cpu)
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
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary (fullImageGcPrep3Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch
        (fullImageGcPrep3Returned profiles before).bus.machine.arch ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.arch =
        SectorLisp.X86.gcMovePrep3 before.bus.machine.arch ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.prefetch.bytes = [0x3c] ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.prefetch.nextOffset = 462 ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.arch.ip = 461 ∧
      (fullImageGcPrep3Returned profiles before).inputs = before.inputs ∧
      (fullImageGcPrep3Returned profiles before).world = before.world ∧
      RuntimePatchesLoaded image (fullImageGcPrep3Returned profiles before).bus.machine.arch ∧
      BusControl.grantDecision (fullImageGcPrep3Returned profiles before).bus
        (fullImageGcPrep3Returned profiles before).inputs.hold = none ∧
      InterruptControl.chooseBoundary (fullImageGcPrep3Returned profiles before).bus.machine.arch.flags
        (fullImageGcPrep3Returned profiles before).bus.machine.pending
        (fullImageGcPrep3Returned profiles before).bus.machine.recognition
        (fullImageGcPrep3Returned profiles before).inputs.intr = .executeNext := by
  let first := fullImageGcPrepReturned .mov profiles before
  let second := fullImageGcPrepReturned .add profiles first
  let final := fullImageGcPrepReturned .sub profiles second
  have firstRuntime : RuntimePatchesLoaded image first.bus.machine.arch := runtime
  have secondRuntime : RuntimePatchesLoaded image second.bus.machine.arch := runtime
  have firstDecision := fullImageGcPrepReturned_decision .mov profiles before noNmi noIntr noTrap
  have secondDecision := fullImageGcPrepReturned_decision .add profiles first noNmi noIntr noTrap
  have finalDecision := fullImageGcPrepReturned_decision .sub profiles second noNmi noIntr noTrap
  have firstGrant := fullImageGcPrepReturned_noGrant .mov profiles before unlocked noGrant
  have secondGrant := fullImageGcPrepReturned_noGrant .add profiles first rfl firstGrant
  have finalGrant := fullImageGcPrepReturned_noGrant .sub profiles second rfl secondGrant
  have firstEntry : first.bus.machine.arch.ip = 457 := by
    change before.bus.machine.arch.ip + 2 = 457
    rw [entry]
    rfl
  have secondEntry : second.bus.machine.arch.ip = 459 := by
    change first.bus.machine.arch.ip + 2 = 459
    rw [firstEntry]
    rfl
  have finalEntry : final.bus.machine.arch.ip = 461 := by
    change second.bus.machine.arch.ip + 2 = 461
    rw [secondEntry]
    rfl
  have step1 := fullCompile_gc_move_fresh_event_step profiles haltProfile waitProfile compiled runtime cs
    fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have step2 := fullCompile_gc_prep_event_step (before := first) .add profiles haltProfile waitProfile
    compiled firstRuntime cs rfl rfl owner platform rfl rfl noReset previousReset boundary idle noAcknowledge firstDecision
  have step3 := fullCompile_gc_prep_event_step (before := second) .sub profiles haltProfile waitProfile
    compiled secondRuntime cs rfl rfl owner platform rfl rfl noReset previousReset boundary idle noAcknowledge secondDecision
  have core1 := fullCompile_gc_prep_returned_core .mov profiles before compiled runtime cs entry
  have core2 := fullCompile_gc_prep_returned_core .add profiles first compiled firstRuntime cs firstEntry
  have core3 := fullCompile_gc_prep_returned_core .sub profiles second compiled secondRuntime cs secondEntry
  have finalArch : final.bus.machine.arch = SectorLisp.X86.gcMovePrep3 before.bus.machine.arch := by
    change fullImageGcPrepArch .sub (fullImageGcPrepArch .add (fullImageGcPrepArch .mov before.bus.machine.arch)) = _
    rw [fullImageGc_prep_arch,fullImageGc_prep_arch,fullImageGc_prep_arch]
    rfl
  exact ⟨_,RunControl.Steps.next step1 (RunControl.Steps.next step2 (RunControl.Steps.next step3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),finalArch,rfl,rfl,finalEntry,rfl,
    coherent.symm,runtime,finalGrant,finalDecision⟩


theorem fullCompile_gc_move8_fresh_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 455)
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
    (ds : before.bus.machine.arch.segments .ds = 0x7c0)
    (es : before.bus.machine.arch.segments .es = 0x7c0)
    (sourceBound : ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .si).toNat +
      ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .cx).toNat < 65536)
    (destinationBound : ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .di).toNat +
      ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .cx).toNat < 65536) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch) ∧
      final.world = (SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch)).memory ∧
      final.inputs = before.inputs ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageGcPrep3Returned profiles before
  obtain ⟨events,trace,core,arch,queue,cursor,middleEntry,inputs,world,runtimeMiddle,
      grantMiddle,decisionMiddle⟩ := fullCompile_gc_prep3_fresh_event_execution
    profiles haltProfile waitProfile compiled runtime cs entry fresh next owner platform coherent
    running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have sourceMiddle : (middle.bus.machine.arch.regs .si).toNat +
      (middle.bus.machine.arch.regs .cx).toNat < 65536 := by
    rw [arch]
    exact sourceBound
  have destinationMiddle : (middle.bus.machine.arch.regs .di).toNat +
      (middle.bus.machine.arch.regs .cx).toNat < 65536 := by
    rw [arch]
    exact destinationBound
  obtain ⟨final,tailEvents,tailTrace,tailCore,tailArch,tailWorld,tailInputs,tailIp,
      tailQueue,tailCursor,tailMemory,runtimeFinal,tailQuiet⟩ :=
    fullCompile_gc_cmp_rep_mov_pop_ret_event_execution (before := middle)
      profiles haltProfile waitProfile compiled runtimeMiddle cs middleEntry queue cursor owner
      platform rfl rfl noReset previousReset boundary idle noAcknowledge decisionMiddle rfl
      grantMiddle noNmi noIntr noTrap forward ds es sourceMiddle destinationMiddle
  have finalArch : final.bus.machine.arch =
      SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch) := by
    rw [tailArch,arch]
    rfl
  have finalWorld : final.world =
      (SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch)).memory := by
    rw [← finalArch]
    exact tailMemory.symm
  exact ⟨final,_,RunControl.steps_trans trace tailTrace,
    fullImageGcArchitectureCore_steps_trans core tailCore,finalArch,finalWorld,
    tailInputs.trans inputs,tailQueue,tailCursor,runtimeFinal,{ tailQuiet with inputs := tailQuiet.inputs.trans inputs }⟩


theorem fullCompile_gc_move8_fresh_staged_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 455)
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
    (stack : (before.bus.machine.arch.regs .sp).toNat + 3 < 32768)
    (initialBound : image.initialHeap.size ≤ mark) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch) ∧
      SectorLisp.X86.MachineHeap final.bus.machine.arch (C.compactHeap h mark base count) (mark+count) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+4 ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageGcMoveEventFrame before.bus.machine.arch final.bus.machine.arch mark count := by
  let prep := SectorLisp.X86.gcMovePrep3 before.bus.machine.arch
  have prepSi : prep.regs .si = SectorLisp.X86.encodeCell base := by
    exact (SectorLisp.X86.gc_move_prep_reg_frame before.bus.machine.arch .si
      (by decide) (by decide) (by decide)).trans si
  have prepDi : prep.regs .di = SectorLisp.X86.encodeCell mark :=
    (SectorLisp.X86.gc_move_prep_di_cx before.bus.machine.arch).1.trans dx
  have prepCx : prep.regs .cx = BitVec.ofNat 16 (4*count) :=
    SectorLisp.X86.gc_move_prep_count heap si
  have capacity := heap.capacity
  have order := heap.order
  have countNat : (prep.regs .cx).toNat = 4*count := by
    rw [prepCx]
    simp only [BitVec.toNat_ofNat]
    omega
  have siNat : (prep.regs .si).toNat = 32768+4*base := by
    rw [prepSi,SectorLisp.X86.encodeCell_toNat (by omega)]
  have diNat : (prep.regs .di).toNat = 32768+4*mark := by
    rw [prepDi,SectorLisp.X86.encodeCell_toNat (by omega)]
  have sourceBound : (prep.regs .si).toNat+(prep.regs .cx).toNat < 65536 := by
    rw [siNat,countNat]
    omega
  have destinationBound : (prep.regs .di).toNat+(prep.regs .cx).toNat < 65536 := by
    rw [diNat,countNat]
    omega
  obtain ⟨final,events,trace,core,arch,world,inputs,queue,cursor,runtimeFinal,quietFinal⟩ :=
    fullCompile_gc_move8_fresh_event_execution profiles haltProfile waitProfile compiled runtime cs entry
      fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge
      decision unlocked noGrant noNmi noIntr noTrap forward heap.ds es sourceBound destinationBound
  obtain ⟨semanticCore,represented,runtimeOut,codeOut,dataOut,returned,savedEnvironment,outSp,outAx,
      outSegments,outDirection⟩ := fullCompile_gc_move_tail compiled heap closed runtime code data
    entry cs es ss forward si dx stack initialBound
  have representedFinal : SectorLisp.X86.MachineHeap final.bus.machine.arch
      (C.compactHeap h mark base count) (mark+count) := by rw [arch]; exact represented
  have codeFinal : CodeBytesLoaded image final.bus.machine.arch := by rw [arch]; exact codeOut
  have dataFinal : DataBytesLoaded image final.bus.machine.arch := by rw [arch]; exact dataOut
  have returnedFinal : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch
      .ss (before.bus.machine.arch.regs .sp+2) := by rw [arch]; exact returned
  have savedFinal : final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch
      .ss (before.bus.machine.arch.regs .sp) := by rw [arch]; exact savedEnvironment
  have spFinal : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+4 := by
    rw [arch]; exact outSp
  have axFinal : final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax := by
    rw [arch]; exact outAx
  have coherentFinal : final.world = final.bus.machine.arch.memory := by rw [arch,world]
  exact ⟨final,events,trace,core,arch,representedFinal,runtimeFinal,codeFinal,dataFinal,
    returnedFinal,savedFinal,spFinal,axFinal,coherentFinal,inputs,queue,cursor,quietFinal,
    fullImageGc_move_event_frame_of_arch arch heap es ss forward si dx⟩

end SlispCompiler.Correctness
