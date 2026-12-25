import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishMemoryTransport
import SlispCompiler.Correctness.FullImageGcFinishToAllocationCpuEvents
import SlispCompiler.Correctness.FullImageConsAllocationFourCpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- SAME thirteen-step post-cdr witness performs actual pair writes and reaches246.
CX remains CAR until the next runtime LEA; no successful history premise is assumed. -/
theorem fullCompile_gc_finish_allocation_cpu_event_execution {text : String} {image : Image}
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
    ∃ target allocation final prefixEvents events,
      lookupLabel image.labels 6 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) prefixEvents (.ordinary allocation) ∧
      SectorLisp.X86.RuntimeCore.Steps 9 before.bus.machine.arch allocation.bus.machine.arch ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 13 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.cons3 allocation.bus.machine.arch).memory ∧
      final.bus.machine.arch.regs .cx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .di = SectorLisp.X86.encodeCell nextCell ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .bx = 2 ∧ final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      (∀ r, r ≠ .cx → r ≠ .di → final.bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageConsAllocationQuiet allocation final ∧
      final.bus.machine.arch.ip = 246 ∧ final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 246 ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcAdjust3 (SectorLisp.X86.cons6 (fullImageGcFinishConsAfterHeapSkip before.bus.machine.arch target))).memory ∧ final.inputs = before.inputs := by
  obtain ⟨target,middle,prefixEvents,found,trace,core,staged,rm,cm,dm,regs,sp,segments,direction,
    returnWord,callerWords,ip,carry,queue,cursor,world,inputs,middleOwner,middleRunning,middleReset,
    middleBoundary,middleIdle,middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision,middleMemory⟩ :=
    fullCompile_gc_finish_to_allocation_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper heapRoom
      fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have middleCs := (congrFun segments .cs).trans cs
  have middleSs := (congrFun segments .ss).trans ss
  have middleBx : middle.bus.machine.arch.regs .bx = 2 := by simpa using (regs .bx).trans bx
  have reset : middle.inputs.reset = false := by rw [inputs];exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs];exact noIntr
  obtain ⟨final,tailEvents,tailRun,tailCore,memoryFinal,regsFinal,rf,cf,df,quiet,callers,finalIp,finalQueue,finalCursor⟩ :=
    fullCompile_cons_allocation_four_cpu_event_execution profiles haltProfile waitProfile compiled rm cm dm middleCs found ip staged.ds middleSs middleBx staged.frontier heapRoom staticBound
      queue cursor middleOwner platform world middleRunning reset middleReset middleBoundary middleIdle middleAck middleDecision middleUnlocked middleGrant middleNmi intr middleTrap
  have finalCx : final.bus.machine.arch.regs .cx = middle.bus.machine.arch.regs .di := by rw [regsFinal];rfl
  have finalDi : final.bus.machine.arch.regs .di = middle.bus.machine.arch.regs .cx := by rw [regsFinal];rfl
  have finalAx := quiet.ax.trans (by simpa using regs .ax)
  have finalSp := quiet.sp.trans sp
  have frameRegs (r : SectorLisp.X86.Reg) (notCx : r ≠ .cx) (notDi : r ≠ .di) :
      final.bus.machine.arch.regs r = before.bus.machine.arch.regs r := by
    have untouched : (SectorLisp.X86.cons3 middle.bus.machine.arch).regs r = middle.bus.machine.arch.regs r := by
      cases r <;> simp_all [SectorLisp.X86.cons3,SectorLisp.X86.cons2,SectorLisp.X86.cons1,SectorLisp.X86.execute,
        SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.writeOperand,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory]
    exact (congrFun regsFinal r).trans (untouched.trans (by simpa [notDi] using regs r))
  have finalCallers : ∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    intro caller above below;exact (callers caller below).trans (callerWords caller above below)
  have finalReturn : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 := by
    rw [quiet.sp];exact (callers _ (by rw [sp];omega)).trans returnWord
  exact ⟨target,middle,final,prefixEvents,_,found,trace,core,RunControl.steps_trans trace tailRun,
    fullImageConsCpu_steps_trans core tailCore,memoryFinal,
    finalCx.trans (by simpa using regs .di),finalDi.trans staged.frontier,finalAx,quiet.bx.trans middleBx,finalSp,frameRegs,
    quiet.segments.trans segments,(congrArg SectorLisp.X86.Flags.direction quiet.flags).trans direction,
    finalReturn,finalCallers,rf,cf,df,quiet,finalIp,finalQueue,finalCursor,
    memoryFinal.trans (fullImageGcFinishAllocation_cons_memory target middleMemory segments regs),quiet.inputs.trans inputs⟩

end SlispCompiler.Correctness
