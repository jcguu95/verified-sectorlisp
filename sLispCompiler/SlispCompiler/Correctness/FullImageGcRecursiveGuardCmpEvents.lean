import SlispCompiler.Correctness.FullImageGcPatchEventBridge
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual raw304 patch and generated guard CMP start from arbitrary staged
next and a real recursive return slot. No outer caller or successful recursive
history is a premise. Compiler RAM and stack budget derive carry=false. -/
theorem fullCompile_gc_recursive_guard_cmp2_staged_event_refinement {text : String} {image : Image}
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
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcGuardAfterCmp before.bus.machine.arch target ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = (if target % 2 = 0 then [] else [0x72]) ∧
      final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 4 else 5)) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+4) ∧ final.bus.machine.arch.flags.carry = false ∧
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
  have floor := stackBudget.entryFloor
  obtain ⟨target,found,_,_⟩ := fullCompile_nativeGcStackGuardCode compiled
  let middle := fullImageGcPatchReturned profiles target before
  have patchStep := fullCompile_gc_patch_event_step profiles haltProfile waitProfile compiled runtime cs found fresh next owner
    platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have patchCore := fullCompile_gc_patch_returned_core profiles before compiled runtime cs found entry
  obtain ⟨queue,cursor,patchIp,patchRegs,patchSegments,memory,patchFlags,patchWorld,inputs⟩ := fullImageGc_patch_returned_frame profiles target before
  have middleIp := fullImageGc_patch_returned_ip profiles target before entry
  have nativeCursor : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 target := (cursor.trans patchIp.symm).trans middleIp
  change middle.bus.machine.arch.regs = before.bus.machine.arch.regs at patchRegs
  change middle.bus.machine.arch.segments = before.bus.machine.arch.segments at patchSegments
  change middle.bus.machine.arch.memory = before.bus.machine.arch.memory at memory
  change middle.world = before.bus.machine.arch.memory at patchWorld
  change middle.inputs = before.inputs at inputs
  obtain ⟨patchOwner,middleRunning,patchReset,patchBoundary,patchIdle,patchAck,middleUnlocked,patchNmi⟩ := fullImageGc_patch_returned_control profiles target before
  have arch : middle.bus.machine.arch = fullImageGcPatchAfter before.bus.machine.arch target := by rfl
  have staged : SectorLisp.X86.StagedHeap middle.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame heap (congrFun patchSegments .ds) memory (congrFun patchRegs .cx)
  have runtimeMiddle : RuntimePatchesLoaded image middle.bus.machine.arch := by
    intro offset byte selected; rw [memory]; exact runtime offset byte selected
  have codeMiddle : CodeBytesLoaded image middle.bus.machine.arch := by
    intro offset byte selected; rw [memory]; exact code offset byte selected
  have dataMiddle : DataBytesLoaded image middle.bus.machine.arch := by
    intro offset byte selected; rw [memory]; exact data offset byte selected
  have sp : middle.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := congrFun patchRegs .sp
  have world : middle.world = middle.bus.machine.arch.memory := patchWorld.trans memory.symm
  have returnWord := (fullImageGc_patch_returned_return_word profiles target before).trans returnAddress
  have callerWords : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset _ _; exact fullImageGc_patch_returned_stack_word profiles target before offset
  have middleOwner := patchOwner.trans owner
  have middleReset := patchReset.trans previousReset
  have middleBoundary := patchBoundary.trans boundary
  have middleIdle := patchIdle.trans idle
  have middleAck := patchAck.trans noAcknowledge
  have middleNmi := patchNmi.trans noNmi
  have middleTrap := (congrArg SectorLisp.X86.Flags.trap patchFlags).trans noTrap
  have middleGrant := fullImageGcPatchReturned_noGrant profiles target before unlocked noGrant
  have middleDecision := fullImageGcPatchReturned_decision profiles target before noNmi noIntr noTrap
  have trace := RunControl.Steps.next patchStep (RunControl.Steps.refl (.ordinary middle))
  have core : SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch middle.bus.machine.arch := .succ patchCore (.zero _)
  let final := fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) middle
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    exact (congrFun patchSegments .cs).trans cs
  have middleDs : middle.bus.machine.arch.segments .ds = BitVec.ofNat 16 image.layout.segment := by
    rw [staged.ds,(fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have middleFloor : 16416 ≤ (middle.bus.machine.arch.regs .sp).toNat := by rw [sp]; exact floor
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  have step := fullCompile_gc_guard_cmp_event_step (before := middle) profiles haltProfile waitProfile compiled
    codeMiddle middleCs found queue nativeCursor middleOwner platform world middleRunning reset middleReset
    middleBoundary middleIdle middleAck middleDecision middleGrant
  have cmpCore := fullCompile_gc_guard_cmp_returned_core profiles middle compiled codeMiddle middleCs found middleIp
  obtain ⟨archEquation,queueEquation,regsEquation,segmentsEquation,memoryEquation,ipEquation,worldEquation,inputsEquation⟩ :=
    fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) middle
  obtain ⟨ownerEquation,finalRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,
    finalUnlocked,nmiEquation,trapEquation⟩ := fullImageGc_guard_cmp_returned_control profiles (BitVec.ofNat 16 target) middle
  have finalArch : final.bus.machine.arch = fullImageGcGuardAfterCmp before.bus.machine.arch target := by
    rw [archEquation,fullImageGc_guard_cmp_arch,arch]; rfl
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun segmentsEquation .ds) memoryEquation (congrFun regsEquation .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact dataMiddle offset byte member
  have finalRegs : final.bus.machine.arch.regs = before.bus.machine.arch.regs := regsEquation.trans patchRegs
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
  have finalReturn : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = BitVec.ofNat 16 returnIp :=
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
