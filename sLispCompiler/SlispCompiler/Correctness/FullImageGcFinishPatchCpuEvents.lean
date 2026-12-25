import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishEntryCpuEvents
import SlispCompiler.Correctness.FullImageConsPatchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual POP320/CALL321/JMP240 reaches compiler label6 in three Core
steps, carrying the same return324, staged heap and parent caller words. -/
theorem fullCompile_gc_finish_patch_cpu_event_execution {text : String} {image : Image}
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
    ∃ target final events,
      lookupLabel image.labels 6 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ r, final.bus.machine.arch.regs r = if r = .di then SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp) else before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcFinish2 before.bus.machine.arch).memory := by
  obtain ⟨middle,entryEvents,trace,core,staged,runtimeMiddle,codeMiddle,dataMiddle,regs,sp,segments,flags,
    returnWord,callerWords,middleIp,queue,cursor,world,inputs,middleOwner,middleRunning,middleReset,
    middleBoundary,middleIdle,middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision,middleMemory⟩ :=
      fullCompile_gc_finish_entry_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper
        fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  obtain ⟨target,found,_,_⟩ := fullCompile_nativeConsCode compiled
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment :=
    (congrFun segments .cs).trans cs
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  obtain ⟨final,patchEvent,patchStep,patchCore,ip,finalQueue,finalCursor,frame⟩ :=
    fullCompile_cons_patch_event_execution profiles haltProfile waitProfile compiled runtimeMiddle middleCs found middleIp
      queue cursor middleOwner platform world middleRunning reset middleReset middleBoundary middleIdle middleAck middleDecision
      middleUnlocked middleGrant middleNmi intr middleTrap
  have patchCpu := fullImage_native_cpu_step_restrict
    (fullCompile_cons_patch_returned_cpu profiles middle compiled runtimeMiddle middleCs found middleIp) patchCore
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun frame.segments .ds) frame.memory (congrFun frame.regs .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [frame.memory]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [frame.memory]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [frame.memory]; exact dataMiddle offset byte member
  have finalRegs (r : SectorLisp.X86.Reg) := (congrFun frame.regs r).trans (regs r)
  have finalSp := (congrFun frame.regs .sp).trans sp
  have finalCallers (caller : Word) (above : (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat)
      (below : caller.toNat+1 < 32768) := (frame.stackWord caller).trans (callerWords caller above below)
  exact ⟨target,final,_,found,RunControl.steps_trans trace (RunControl.Steps.next patchStep (.refl _)),
    fullImageConsCpu_steps_trans core (.succ patchCpu (.zero _)),finalStaged,finalRuntime,finalCode,finalData,
    finalRegs,finalSp,frame.segments.trans segments,frame.flags.trans flags,frame.returnWord.trans returnWord,finalCallers,
    ip,finalQueue,finalCursor,frame.world.trans frame.memory.symm,frame.inputs.trans inputs,frame.owner.trans middleOwner,
    frame.running,frame.reset.trans middleReset,frame.phase.trans middleBoundary,frame.idle.trans middleIdle,frame.ack.trans middleAck,
    frame.unlocked,frame.nmi.trans middleNmi,(congrArg SectorLisp.X86.Flags.trap frame.flags).trans middleTrap,frame.grant,frame.decision,frame.memory.trans middleMemory⟩

end SlispCompiler.Correctness
