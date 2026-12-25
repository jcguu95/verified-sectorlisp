import SlispCompiler.Correctness.FullImageGcCallerPatchEvents
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Caller and guard CMP share one six-step event/Core witness. Stack budget
supplies the guard floor, and compiler RAM supplies16416; neither a successful
collector history nor a caller-selected return word is an input. -/
theorem fullCompile_gc_caller_guard_cmp6_staged_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 448)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 448)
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
    {h : Heap} {mark base : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base base)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (rootWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodeCell mark)
    (stackUpper : (before.bus.machine.arch.regs .sp).toNat+1 < 32768)
    {fuel : Nat} (stackBudget : FullImageGcRecursiveStackBudget fuel before.bus.machine.arch) :
    ∃ target final events,
      lookupLabel image.labels 7 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcGuardAfterCmp (SectorLisp.X86.gcCall4 before.bus.machine.arch) target ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base base ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs = (SectorLisp.X86.gcCall4 before.bus.machine.arch).regs ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = SectorLisp.X86.write16 before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp)) 455 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = (if target % 2 = 0 then [] else [0x72]) ∧
      final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 4 else 5)) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+4) ∧ final.bus.machine.arch.flags.carry = false ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 455 ∧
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
  have floor := stackBudget.entryFloor
  have lower : 4096 ≤ (before.bus.machine.arch.regs .sp).toNat := by omega
  obtain ⟨target,middle,events,found,trace,core,arch,staged,runtimeMiddle,codeMiddle,dataMiddle,
    dx,si,di,ax,sp,memory,world,inputs,queue,cursor,middleIp,returnWord,callerWords,
    middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,middleAck,middleUnlocked,
    middleNmi,middleTrap,middleGrant,middleDecision⟩ :=
      fullCompile_gc_caller_patch5_staged_event_refinement profiles haltProfile waitProfile compiled runtime cs
        entry fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge
        decision unlocked noGrant noNmi noIntr noTrap heap code data ss rootWord rootBound savedMark lower stackUpper
  let final := fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) middle
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [arch]; exact cs
  have middleDs : middle.bus.machine.arch.segments .ds = BitVec.ofNat 16 image.layout.segment := by
    rw [staged.ds,(fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have middleFloor : 16416 ≤ (middle.bus.machine.arch.regs .sp).toNat := by rw [sp]; exact floor
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  have step := fullCompile_gc_guard_cmp_event_step (before := middle) profiles haltProfile waitProfile compiled
    codeMiddle middleCs found queue cursor middleOwner platform world middleRunning reset middleReset
    middleBoundary middleIdle middleAck middleDecision middleGrant
  have cmpCore := fullCompile_gc_guard_cmp_returned_core profiles middle compiled codeMiddle middleCs found middleIp
  obtain ⟨archEquation,queueEquation,regsEquation,segmentsEquation,memoryEquation,ipEquation,worldEquation,inputsEquation⟩ :=
    fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) middle
  obtain ⟨ownerEquation,finalRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,
    finalUnlocked,nmiEquation,trapEquation⟩ := fullImageGc_guard_cmp_returned_control profiles (BitVec.ofNat 16 target) middle
  have finalArch : final.bus.machine.arch = fullImageGcGuardAfterCmp (SectorLisp.X86.gcCall4 before.bus.machine.arch) target := by
    rw [archEquation,fullImageGc_guard_cmp_arch,arch]; rfl
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base base :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun segmentsEquation .ds) memoryEquation (congrFun regsEquation .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact dataMiddle offset byte member
  have finalRegs : final.bus.machine.arch.regs = (SectorLisp.X86.gcCall4 before.bus.machine.arch).regs := by
    rw [regsEquation,arch]; rfl
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := by rw [regsEquation]; exact sp
  have finalIp : final.bus.machine.arch.ip = BitVec.ofNat 16 (target+4) :=
    ipEquation.trans (by rw [middleIp]; exact BitVec.ofNat_add_ofNat target 4)
  obtain ⟨finalQueue,finalCursor⟩ := fullCompile_gc_guard_cmp_returned_queue profiles middle compiled codeMiddle middleCs found
  have bound := (fullCompile_gc_guard_code compiled codeMiddle middleCs found).1
  have fixed : middle.bus.machine.arch.segments .cs = 0x2000 := by
    rw [middleCs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  rw [fullImageCode_alignment middle.bus.machine target fixed (by omega)] at finalQueue finalCursor
  have finalQueue' : final.bus.machine.prefetch.bytes = (if target % 2 = 0 then [] else [0x72]) := by
    by_cases even : target % 2 = 0 <;> simpa [even] using finalQueue
  have finalCursor' : final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 4 else 5)) := by
    by_cases even : target % 2 = 0 <;> simpa [even] using finalCursor
  have carry := fullCompile_gc_guard_cmp_returned_carry profiles (BitVec.ofNat 16 target) middle compiled dataMiddle middleDs middleFloor
  have finalReturn : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 455 :=
    (fullImageGc_guard_cmp_returned_return_word profiles (BitVec.ofNat 16 target) middle).trans returnWord
  have finalCallers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above upper
    exact (fullImageGc_guard_cmp_returned_stack_word profiles (BitVec.ofNat 16 target) middle offset).trans
      (callerWords offset above upper)
  have finalGrant := fullImageGc_guard_cmp_returned_noGrant profiles (BitVec.ofNat 16 target) middle middleUnlocked middleGrant
  have finalDecision := fullImageGc_guard_cmp_returned_decision profiles (BitVec.ofNat 16 target) middle middleNmi intr middleTrap
  exact ⟨target,final,_,found,RunControl.steps_trans trace (RunControl.Steps.next step (.refl _)),
    fullImageGcArchitectureCore_steps_trans core (.succ cmpCore (.zero _)),finalArch,finalStaged,
    finalRuntime,finalCode,finalData,finalRegs,finalSp,memoryEquation.trans memory,
    worldEquation.trans memoryEquation.symm,inputsEquation.trans inputs,finalQueue',finalCursor',finalIp,
    carry,finalReturn,finalCallers,ownerEquation.trans middleOwner,finalRunning,resetEquation.trans middleReset,
    boundaryEquation.trans middleBoundary,idleEquation.trans middleIdle,ackEquation.trans middleAck,
    finalUnlocked,nmiEquation.trans middleNmi,trapEquation.trans middleTrap,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
