import SlispCompiler.Correctness.FullImageConsHeapTailCpuEvents
import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishHeapCmpCpuEvents
import SlispCompiler.Correctness.FullImageConsHeapTailExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The SAME actual post-cdr finish prefix reaches label6's allocation entry through both
actual stack and heap guards. Both no-overflow branches are derived from memory/resources. -/
theorem fullCompile_gc_finish_to_allocation_cpu_event_execution {text : String} {image : Image}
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
    ∃ target final events,
      lookupLabel image.labels 6 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ r, final.bus.machine.arch.regs r = if r = .di then SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp) else before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+24) ∧
      (final.bus.machine.arch.flags.carry = true ∨ final.bus.machine.arch.flags.zero = true) ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+24) ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcFinish2 before.bus.machine.arch).memory := by
  obtain ⟨target,middle,entryEvents,found,trace,core,staged,runtimeMiddle,codeMiddle,dataMiddle,regs,sp,segments,direction,
    returnWord,callerWords,middleIp,carry,queue,cursor,world,inputs,middleOwner,middleRunning,middleReset,
    middleBoundary,middleIdle,middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision,middleMemory⟩ :=
      fullCompile_gc_finish_heap_cmp_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper heapRoom
        fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := (congrFun segments .cs).trans cs
  have reset : middle.inputs.reset = false := by rw [inputs];exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs];exact noIntr
  have next' : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12+4+(if (target+12) % 2 = 0 then 0 else 1)) := by
    by_cases even : target % 2 = 0 <;> simpa [Nat.add_mod,even,Nat.add_assoc] using cursor
  have queue' : middle.bus.machine.prefetch.bytes = if (target+12) % 2 = 0 then [] else [0x77] := by
    simpa [Nat.add_mod] using queue
  have entry' : middle.bus.machine.arch.ip = BitVec.ofNat 16 (target+12+4) := by
    simpa [Nat.add_assoc] using middleIp
  obtain ⟨final,tailEvents,tailTrace,tailCore,_,regsEquation,segmentsEquation,memoryEquation,flagsEquation,
    worldEquation,inputsEquation,finalQueue,finalCursor,finalIp,returnEquation,callerEquation,
    finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision⟩ :=
    fullCompile_cons_heap_tail2_cpu_event_execution profiles haltProfile waitProfile compiled codeMiddle middleCs found rfl queue' next' middleOwner
      platform world middleRunning reset middleReset middleBoundary middleIdle middleAck middleDecision entry' carry middleUnlocked middleGrant
      middleNmi intr middleTrap
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun segmentsEquation .ds) memoryEquation (congrFun regsEquation .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member;rw [memoryEquation];exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member;rw [memoryEquation];exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member;rw [memoryEquation];exact dataMiddle offset byte member
  have finalRegs (r : SectorLisp.X86.Reg) := (congrFun regsEquation r).trans (regs r)
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := (congrFun regsEquation .sp).trans sp
  have finalDirection := (congrArg SectorLisp.X86.Flags.direction flagsEquation).trans direction
  have finalCarry : final.bus.machine.arch.flags.carry = true ∨ final.bus.machine.arch.flags.zero = true := by
    rw [flagsEquation];exact carry
  have finalCallers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above upper;exact (callerEquation offset).trans (callerWords offset above upper)
  exact ⟨target,final,_,found,RunControl.steps_trans trace tailTrace,
    fullImageConsCpu_steps_trans core tailCore,finalStaged,finalRuntime,finalCode,finalData,finalRegs,finalSp,
    segmentsEquation.trans segments,finalDirection,returnEquation.trans returnWord,finalCallers,(by simpa [Nat.add_assoc] using finalIp),finalCarry,finalQueue,(by simpa [Nat.add_assoc] using finalCursor),
    worldEquation.trans memoryEquation.symm,inputsEquation.trans inputs,finalOwner,finalRunning,finalReset,finalBoundary,
    finalIdle,finalAck,finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision,memoryEquation.trans middleMemory⟩

end SlispCompiler.Correctness
