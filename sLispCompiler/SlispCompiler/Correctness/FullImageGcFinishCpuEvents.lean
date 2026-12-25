import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishConsTailCpuEvents
import SlispCompiler.Correctness.FullImageGcAdjustSuffixCpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- SAME nineteen-step actual post-cdr finish returns through the original parent slot. -/
theorem fullCompile_gc_finish19_cpu_event_execution {text : String} {image : Image}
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
      final.bus.machine.arch.regs .ax = (SectorLisp.X86.encodeCell nextCell-before.bus.machine.arch.regs .si)+before.bus.machine.arch.regs .dx ∧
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
  obtain ⟨target,allocation,middle,events,found,run,core,memory,cx,ax,di,sp,regs,segments,direction,ip,queue,cursor,callerWords,rm,cm,dm,
    world,middleOwner,middleRunning,middleNoReset,middleReset,middleBoundary,middleIdle,middleAck,middleUnlocked,middleNmi,middleIntr,
    middleTrap,middleGrant,middleDecision,middleMemory,middleInputs⟩ :=
    fullCompile_gc_finish_cons_tail_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper bx staticBound heapRoom
      fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have middleCs := (congrFun segments .cs).trans cs
  obtain ⟨final,tailEvents,tailRun,tailCore,frame,rf,cf,df⟩ :=
    fullCompile_gc_adjust_suffix_cpu_event_execution profiles haltProfile waitProfile compiled rm cm dm middleCs ip queue cursor middleOwner platform world middleRunning
      middleNoReset middleReset middleBoundary middleIdle middleAck middleDecision middleUnlocked middleGrant middleNmi middleIntr middleTrap
  have finalAx : final.bus.machine.arch.regs .ax = (SectorLisp.X86.encodeCell nextCell-before.bus.machine.arch.regs .si)+before.bus.machine.arch.regs .dx := by
    rw [frame.ax,ax,regs .si (by decide) (by decide) (by decide) (by decide),regs .dx (by decide) (by decide) (by decide) (by decide)]
  have callerNat : (before.bus.machine.arch.regs .sp+2).toNat = (before.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl,show 2^16=65536 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have finalIp : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [frame.ip,sp];exact callerWords _ (by rw [callerNat];omega) (by rw [callerNat];omega)
  have finalCallers : ∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    intro caller above below;exact (frame.callers caller).trans (callerWords caller above below)
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+4 := by rw [frame.sp,sp];rw [BitVec.add_assoc];rfl
  exact ⟨target,allocation,final,_,found,RunControl.steps_trans run tailRun,fullImageConsCpu_steps_trans core tailCore,
    frame.memory.trans memory,(frame.regs .cx (by decide) (by decide)).trans cx,finalAx,(frame.regs .di (by decide) (by decide)).trans di,
    finalSp,(fun r na nc nd ns => (frame.regs r na ns).trans (regs r na nc nd ns)),frame.segments.trans segments,frame.direction.trans direction,
    finalIp,frame.queue,frame.cursor,finalCallers,rf,cf,df,frame.world,frame.owner,frame.running,frame.noReset,frame.reset,frame.phase,frame.idle,frame.ack,
    frame.unlocked,frame.nmi,frame.intr,frame.trap,frame.grant,frame.decision,
    frame.memory.trans middleMemory,frame.inputs.trans middleInputs⟩

end SlispCompiler.Correctness
