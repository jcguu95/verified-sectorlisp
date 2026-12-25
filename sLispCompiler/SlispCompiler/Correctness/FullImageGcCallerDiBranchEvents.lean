import SlispCompiler.Correctness.FullImageGcCallerDiCmpEvents
import SlispCompiler.Correctness.FullImageGcDiBranchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual native JC extends the SAME nine-step witness, with neither
carry outcome assumed. Real compiler route bytes determine parsing; retirement
flushes taken branches and preserves the actual queuedE9 when untaken. -/
theorem fullCompile_gc_caller_di_branch10_staged_event_refinement {text : String} {image : Image}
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
      SectorLisp.X86.ArchitectureCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcDiAfterBranch (SectorLisp.X86.gcCall4 before.bus.machine.arch) target ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base base ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs = (SectorLisp.X86.gcCall4 before.bus.machine.arch).regs ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = SectorLisp.X86.write16 before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp)) 455 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = fullImageGcDiBranchQueue target final.bus.machine.arch.flags.carry ∧
      final.bus.machine.prefetch.nextOffset = fullImageGcDiBranchCursor target final.bus.machine.arch.flags.carry ∧
      final.bus.machine.arch.ip = fullImageGcDiBranchIp target final.bus.machine.arch.flags.carry ∧ final.bus.machine.arch.flags.carry = decide ((final.bus.machine.arch.regs .di).toNat < (final.bus.machine.arch.regs .dx).toNat) ∧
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
  obtain ⟨target,middle,events,found,trace,core,arch,staged,runtimeMiddle,codeMiddle,dataMiddle,
    regs,sp,memory,world,inputs,queue,cursor,middleIp,carry,returnWord,callerWords,
    middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,middleAck,middleUnlocked,
    middleNmi,middleTrap,middleGrant,middleDecision⟩ :=
      fullCompile_gc_caller_di_cmp9_staged_event_refinement profiles haltProfile waitProfile compiled runtime cs
        entry fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
        unlocked noGrant noNmi noIntr noTrap heap code data ss rootWord rootBound savedMark stackUpper stackBudget
  let final := fullImageGcDiBranchReturned profiles target middle
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [arch,fullImageGc_di_after_cmp_segments]; exact cs
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  have step := fullCompile_gc_di_branch_event_step (before := middle) profiles haltProfile waitProfile compiled
    codeMiddle middleCs found queue cursor middleOwner platform world middleRunning reset middleReset
    middleBoundary middleIdle middleAck middleDecision
  have branchCore := fullCompile_gc_di_branch_returned_core profiles middle compiled codeMiddle middleCs found middleIp
  obtain ⟨regsEquation,segmentsEquation,memoryEquation,flagsEquation,worldEquation,inputsEquation⟩ :=
    fullImageGc_guard_tail_returned_frame .branch profiles (target+10) middle
  change final.bus.machine.arch.regs = middle.bus.machine.arch.regs at regsEquation
  change final.bus.machine.arch.segments = middle.bus.machine.arch.segments at segmentsEquation
  change final.bus.machine.arch.memory = middle.bus.machine.arch.memory at memoryEquation
  change final.bus.machine.arch.flags = middle.bus.machine.arch.flags at flagsEquation
  change final.world = middle.bus.machine.arch.memory at worldEquation
  change final.inputs = middle.inputs at inputsEquation
  obtain ⟨ownerEquation,finalRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,finalUnlocked,nmiEquation⟩ :=
    fullImageGc_guard_tail_returned_control .branch profiles (target+10) middle
  have finalArch : final.bus.machine.arch = fullImageGcDiAfterBranch (SectorLisp.X86.gcCall4 before.bus.machine.arch) target := by
    unfold final fullImageGcDiBranchReturned
    rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch,arch]; rfl
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base base :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun segmentsEquation .ds) memoryEquation (congrFun regsEquation .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact dataMiddle offset byte member
  have finalRegs : final.bus.machine.arch.regs = (SectorLisp.X86.gcCall4 before.bus.machine.arch).regs := regsEquation.trans regs
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := by rw [regsEquation]; exact sp
  have flagsCarry : final.bus.machine.arch.flags.carry = middle.bus.machine.arch.flags.carry := congrArg SectorLisp.X86.Flags.carry flagsEquation
  obtain ⟨queueEquation,cursorEquation⟩ := fullImageGc_di_branch_returned_queue profiles target middle middleIp
  have finalQueue : final.bus.machine.prefetch.bytes = fullImageGcDiBranchQueue target final.bus.machine.arch.flags.carry := by
    rw [flagsCarry]; exact queueEquation
  have finalCursor : final.bus.machine.prefetch.nextOffset = fullImageGcDiBranchCursor target final.bus.machine.arch.flags.carry := by
    rw [flagsCarry]; exact cursorEquation
  have finalIp : final.bus.machine.arch.ip = fullImageGcDiBranchIp target final.bus.machine.arch.flags.carry := by
    rw [flagsCarry]; exact fullImageGc_di_branch_returned_ip profiles target middle middleIp
  have finalCarry : final.bus.machine.arch.flags.carry = decide ((final.bus.machine.arch.regs .di).toNat < (final.bus.machine.arch.regs .dx).toNat) := by
    rw [flagsCarry,regsEquation]; exact carry
  have finalReturn := (fullImageGc_guard_tail_returned_return_word .branch profiles (target+10) middle).trans returnWord
  have finalCallers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above upper
    exact (fullImageGc_guard_tail_returned_stack_word .branch profiles (target+10) middle offset).trans (callerWords offset above upper)
  have finalGrant := fullImageGc_guard_tail_returned_noGrant .branch profiles (target+10) middle middleUnlocked middleGrant
  have finalDecision := fullImageGc_guard_tail_returned_decision .branch profiles (target+10) middle middleNmi intr middleTrap
  exact ⟨target,final,_,found,RunControl.steps_trans trace (RunControl.Steps.next step (.refl _)),
    fullImageGcArchitectureCore_steps_trans core (.succ branchCore (.zero _)),finalArch,finalStaged,finalRuntime,finalCode,finalData,
    finalRegs,finalSp,memoryEquation.trans memory,worldEquation.trans memoryEquation.symm,inputsEquation.trans inputs,
    finalQueue,finalCursor,finalIp,finalCarry,finalReturn,finalCallers,ownerEquation.trans middleOwner,finalRunning,
    resetEquation.trans middleReset,boundaryEquation.trans middleBoundary,idleEquation.trans middleIdle,
    ackEquation.trans middleAck,finalUnlocked,nmiEquation.trans middleNmi,(congrArg SectorLisp.X86.Flags.trap flagsEquation).trans middleTrap,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
