import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishAllocationCpuEvents
import SlispCompiler.Correctness.FullImageConsTailCpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- SAME sixteen-step post-cdr witness restores frontier and returns through actual324. -/
theorem fullCompile_gc_finish_cons_tail_cpu_event_execution {text : String} {image : Image}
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
      SectorLisp.X86.RuntimeCore.Steps 16 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.cons3 allocation.bus.machine.arch).memory ∧
      final.bus.machine.arch.regs .cx = SectorLisp.X86.encodeCell (nextCell+1) ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodeCell nextCell ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
      (∀ r, r ≠ .ax → r ≠ .cx → r ≠ .di → r ≠ .sp → final.bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      final.bus.machine.arch.ip = 324 ∧ final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 324 ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.world = final.bus.machine.arch.memory ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.inputs.reset = false ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.inputs.intr = false ∧ final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcAdjust3 (SectorLisp.X86.cons6 (fullImageGcFinishConsAfterHeapSkip before.bus.machine.arch target))).memory ∧ final.inputs = before.inputs := by
  obtain ⟨target,allocation,middle,prefixEvents,events,found,prefixRun,prefixCore,run,core,memory,cx,di,ax,bxEq,sp,frameRegs,segments,direction,
    returnWord,callerWords,rm,cm,dm,quiet,ip,queue,cursor,canonicalMemory,prefixInputs⟩ :=
    fullCompile_gc_finish_allocation_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper bx staticBound heapRoom
      fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have middleCs := (congrFun segments .cs).trans cs
  obtain ⟨final,tailEvents,tailRun,tailCore,actual,finalCx,finalAx,finalDi,finalSp,tailRegs,tailSegments,tailFlags,tailMemory,
    rf,cf,df,world,inputs,tailIp,finalQueue,tailCursor,callers,finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,
    finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision⟩ :=
    fullCompile_cons_tail_cpu_event_execution profiles haltProfile waitProfile compiled rm middleCs ip queue cursor quiet.owner platform quiet.world quiet.running
      quiet.noReset quiet.reset quiet.phase quiet.idle quiet.ack quiet.decision quiet.unlocked quiet.grant quiet.nmi quiet.intr quiet.trap cm dm
  have cxNext : final.bus.machine.arch.regs .cx = SectorLisp.X86.encodeCell (nextCell+1) := by rw [finalCx,di,SectorLisp.X86.encodeCell_succ]
  have finalIp : final.bus.machine.arch.ip = 324 := tailIp.trans returnWord
  have finalCallers : ∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    intro caller above below;exact (callers caller).trans (callerWords caller above below)
  exact ⟨target,allocation,final,_,found,RunControl.steps_trans run tailRun,fullImageConsCpu_steps_trans core tailCore,
    tailMemory.trans memory,cxNext,finalAx.trans di,finalDi.trans ax,(by rw [finalSp,sp]),(fun r na nc nd ns => (tailRegs r na nc nd ns).trans (frameRegs r nc nd)),tailSegments.trans segments,
    (congrArg SectorLisp.X86.Flags.direction tailFlags).trans direction,finalIp,finalQueue,tailCursor.trans finalIp,finalCallers,rf,cf,df,world,
    finalOwner,finalRunning,(congrArg Inputs.reset inputs).trans quiet.noReset,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,
    (congrArg Inputs.intr inputs).trans quiet.intr,finalTrap,finalGrant,finalDecision,
    tailMemory.trans canonicalMemory,inputs.trans prefixInputs⟩

end SlispCompiler.Correctness
