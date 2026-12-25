import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishCpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Real encoded base/mark ABI and staged bounds derive the renumbered Lisp
pointer returned by the SAME actual nineteen-step finish witness. -/
theorem fullCompile_gc_finish19_pointer_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 320)
    {h : Heap} {mark base nextCell : Nat}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (floor : 16416 ≤ (before.bus.machine.arch.regs .sp).toNat)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3 < 32768)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (staticBound : image.initialHeap.size ≤ nextCell)
    (heapRoom : nextCell+1 < 8192)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (dx : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 320)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ target, ∃ allocation : InputControl.State Memory, ∃ final events,
      lookupLabel image.labels 6 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 19 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.cons3 allocation.bus.machine.arch).memory ∧
      final.bus.machine.arch.regs .cx = SectorLisp.X86.encodeCell (nextCell+1) ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodeGcPtr mark base (.cell nextCell) ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+4 ∧
      (∀ r, r ≠ .ax → r ≠ .cx → r ≠ .di → r ≠ .sp → final.bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.world = final.bus.machine.arch.memory ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.inputs.reset = false ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.inputs.intr = false ∧ final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcAdjust3 (SectorLisp.X86.cons6 (fullImageGcFinishConsAfterHeapSkip before.bus.machine.arch target))).memory ∧ final.inputs = before.inputs := by
  obtain ⟨target,allocation,final,events,found,run,core,memory,cx,ax,di,sp,regs,segments,direction,ip,queue,cursor,callers,rm,cm,dm,
    world,finalOwner,finalRunning,finalNoReset,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,finalIntr,
    finalTrap,finalGrant,finalDecision,canonicalMemory,finalInputs⟩ :=
    fullCompile_gc_finish19_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper bx staticBound heapRoom
      fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have pointer : final.bus.machine.arch.regs .ax = SectorLisp.X86.encodeGcPtr mark base (.cell nextCell) := by
    rw [ax,si,dx]
    exact SectorLisp.X86.gc_adjust_pointer heap.order heap.lower heap.capacity
  exact ⟨target,allocation,final,events,found,run,core,memory,cx,pointer,di,sp,regs,segments,direction,ip,queue,cursor,callers,rm,cm,dm,
    world,finalOwner,finalRunning,finalNoReset,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,finalIntr,
    finalTrap,finalGrant,finalDecision,canonicalMemory,finalInputs⟩

end SlispCompiler.Correctness
