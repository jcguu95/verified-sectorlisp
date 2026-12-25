import SlispCompiler.Correctness.FullImageGcRecursiveGuardCmpCpuEvents
import SlispCompiler.Correctness.FullImageGcGuardTailCpuEvents
import SlispCompiler.Correctness.FullImageGcRecursiveGuardEvents
import SlispCompiler.Correctness.FullImageGcGuardCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual recursive raw304 entry extends the SAME generated-code event
witness, retaining arbitrary staged next and the caller-owned return slot.
The outer raw448 prelude and a successful recursive history are not premises. -/
theorem fullCompile_gc_recursive_guard4_staged_cpu_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 304)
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
    {h : Heap} {mark base nextCell returnIp : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (rootWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (savedMark : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (returnAddress : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = BitVec.ofNat 16 returnIp)
    (stackUpper : (before.bus.machine.arch.regs .sp).toNat+1 < 32768)
    {fuel : Nat} (stackBudget : FullImageGcRecursiveStackBudget fuel before.bus.machine.arch) :
    ∃ target final events,
      lookupLabel image.labels 7 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcGuardAfterSkip before.bus.machine.arch target ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+12) ∧ final.bus.machine.arch.flags.carry = false ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = BitVec.ofNat 16 returnIp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
        offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧
      final.bus.machine.pending.nmi = false ∧ final.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext := by
  obtain ⟨target,middle,events,found,trace,core,arch,staged,runtimeMiddle,codeMiddle,dataMiddle,
    regs,sp,memory,world,inputs,queue,cursor,middleIp,carry,returnWord,callerWords,
    middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,middleAck,middleUnlocked,
    middleNmi,middleTrap,middleGrant,middleDecision⟩ :=
      fullCompile_gc_recursive_guard_cmp2_staged_cpu_event_refinement profiles haltProfile waitProfile compiled runtime cs
        entry fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge
        decision unlocked noGrant noNmi noIntr noTrap heap code data ss rootWord rootBound savedMark returnAddress stackUpper stackBudget
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [arch]; exact cs
  have middleNext : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+4+(if target % 2 = 0 then 0 else 1)) := by
    by_cases even : target % 2 = 0 <;> simpa [even,Nat.add_assoc] using cursor
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  obtain ⟨final,tailEvents,tailTrace,tailCore,tailArch,regsEquation,segmentsEquation,memoryEquation,
    flagsEquation,worldEquation,inputsEquation,finalQueue,finalCursor,finalIp,tailReturn,tailCallers,
    finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,
    finalTrap,finalGrant,finalDecision⟩ :=
      fullCompile_gc_guard_tail2_cpu_event_execution (before := middle) profiles haltProfile waitProfile compiled
        codeMiddle middleCs found queue middleNext middleOwner platform world middleRunning reset middleReset
        middleBoundary middleIdle middleAck middleDecision middleIp carry middleUnlocked middleGrant middleNmi intr middleTrap
  have finalArch : final.bus.machine.arch = fullImageGcGuardAfterSkip before.bus.machine.arch target := by
    rw [tailArch,fullImageGc_guard_tail_arch,fullImageGc_guard_tail_arch,arch]; rfl
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun segmentsEquation .ds) memoryEquation (congrFun regsEquation .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact dataMiddle offset byte member
  have finalRegs : final.bus.machine.arch.regs = before.bus.machine.arch.regs := regsEquation.trans regs
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := by rw [regsEquation]; exact sp
  have finalCarry : final.bus.machine.arch.flags.carry = false := (congrArg (fun flags => flags.carry) flagsEquation).trans carry
  have finalCallers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above upper
    exact (tailCallers offset).trans (callerWords offset above upper)
  exact ⟨target,final,_,found,RunControl.steps_trans trace tailTrace,
    fullImageConsCpu_steps_trans core tailCore,finalArch,finalStaged,finalRuntime,finalCode,finalData,
    finalRegs,finalSp,memoryEquation.trans memory,worldEquation.trans memoryEquation.symm,inputsEquation.trans inputs,
    finalQueue,finalCursor,finalIp,finalCarry,tailReturn.trans returnWord,finalCallers,finalOwner,finalRunning,
    finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
