import SlispCompiler.Correctness.FullImageGcMoveEventExecution
import SlispCompiler.Correctness.FullImageGcMoveTail

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Derive the move capacity from the staged logical heap and actual SUB,
then refine the SAME event witness to compacted heap, executable/static views
and the real stack return. Staged heap and initial image bounds remain explicit. -/
theorem fullCompile_gc_move8_staged_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (queued : before.bus.machine.prefetch.bytes = [0x89])
    (next : before.bus.machine.prefetch.nextOffset = 456)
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
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip := by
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
    fullCompile_gc_move8_event_execution profiles haltProfile waitProfile compiled runtime cs entry
      queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge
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
    returnedFinal,savedFinal,spFinal,axFinal,coherentFinal,inputs,queue,cursor⟩

end SlispCompiler.Correctness
