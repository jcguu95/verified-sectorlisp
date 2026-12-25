import SlispCompiler.Correctness.FullImageGcRecursiveRouteCpuEvents
import SlispCompiler.Correctness.FullImageGcStoppedSuffixCpuEvents
import SlispCompiler.Correctness.FullImageGcRecursiveStoppedEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Source OldPtr derives the unsigned branch. The SAME raw304 route and
actual XCHG249→RET250 return form nine Core steps, preserving the actual
return slot and source root in AX without any successful-history premise. -/
theorem FullImageGcRecursiveEntry.stopped_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    {h : Heap} {mark base nextCell returnIp : Nat} {root : Ptr}
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell root returnIp)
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
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (old : OldPtr mark root)
    {fuel : Nat} (stackBudget : FullImageGcRecursiveStackBudget fuel before.bus.machine.arch) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → final.bus.machine.arch.regs reg = before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 returnIp ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext := by
  have capacity : base < 8192 := by have := pre.staged.capacity; have := pre.staged.lower; omega
  have test : (SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat :=
    (SectorLisp.X86.gc_unsigned_test capacity pre.staged.order pre.rootBound).2 old
  obtain ⟨target,oldTarget,freshTarget,middle,events,found,oldFound,freshFound,oldEq,freshEq,trace,core,staged,
    runtimeMiddle,codeMiddle,dataMiddle,regs,segments,direction,sp,memory,world,inputs,queue,cursor,middleIp,
    carry,di,dx,sourceCarry,returnWord,callerWords,middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,
    middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision⟩ :=
      pre.cpu_event_routes profiles haltProfile waitProfile compiled fresh next owner platform coherent running noReset previousReset
        boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap stackBudget
  have middleEntry : middle.bus.machine.arch.ip = 249 := by
    calc
      middle.bus.machine.arch.ip = BitVec.ofNat 16 249 := by simpa only [test,decide_true,ite_true] using middleIp
      _ = (249 : Word) := rfl
  have core7 : SectorLisp.X86.RuntimeCore.Steps 7 before.bus.machine.arch middle.bus.machine.arch := by
    simpa only [test,decide_true,ite_true] using core
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := (congrFun segments .cs).trans pre.codeSegment
  have middleNext : middle.bus.machine.prefetch.nextOffset = 249 := cursor.trans middleEntry
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  obtain ⟨final,suffixEvents,suffixTrace,suffixCore,finalHeap,finalRuntime,finalCode,finalData,finalAx,finalDi,finalSp,
    finalRegisters,finalSegments,finalFlags,finalMemory,finalWorld,finalInputs,finalIp,finalQueue,finalCursor,finalStack,
    finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision⟩ :=
      fullCompile_gc_stopped_suffix_cpu_event_execution profiles haltProfile waitProfile compiled runtimeMiddle middleCs middleEntry
        queue middleNext middleOwner platform world middleRunning reset middleReset middleBoundary middleIdle middleAck middleDecision
        middleUnlocked middleGrant middleNmi intr middleTrap staged codeMiddle dataMiddle
  have finalDirection : final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction :=
    (congrArg SectorLisp.X86.Flags.direction finalFlags).trans direction
  have finalSp' : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 := by rw [finalSp,sp]
  have finalDi' : final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax := finalDi.trans (congrFun regs .ax)
  have finalStack' (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [finalStack offset]
    simp only [SectorLisp.X86.loadWord,segments,memory]
  exact ⟨final,_,RunControl.steps_trans trace suffixTrace,fullImageConsCpu_steps_trans core7 suffixCore,finalHeap,
    finalRuntime,finalCode,finalData,finalAx.trans di,finalDi',finalSp',(fun reg notAx notDi notSp => (finalRegisters reg notAx notDi notSp).trans (congrFun regs reg)),finalSegments.trans segments,finalDirection,finalMemory.trans memory,
    finalWorld,finalInputs.trans inputs,finalIp.trans returnWord,finalQueue,finalCursor,finalStack',finalOwner,finalRunning,finalReset,
    finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
