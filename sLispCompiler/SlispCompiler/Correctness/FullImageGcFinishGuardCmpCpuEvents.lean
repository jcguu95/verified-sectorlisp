import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageGcFinishPatchCpuEvents
import SlispCompiler.Correctness.FullImageConsGuardCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The SAME actual post-cdr finish prefix also executes label6's stack CMP.
The real data image and preserved SP derive the untaken guard condition. -/
theorem fullCompile_gc_finish_guard_cmp_cpu_event_execution {text : String} {image : Image}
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
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ r, final.bus.machine.arch.regs r = if r = .di then SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp) else before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+4) ∧
      final.bus.machine.arch.flags.carry = false ∧
      final.bus.machine.prefetch.bytes = (if target % 2 = 0 then [] else [0x72]) ∧
      final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 4 else 5)) ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcFinish2 before.bus.machine.arch).memory := by
  obtain ⟨target,middle,entryEvents,found,trace,core,staged,runtimeMiddle,codeMiddle,dataMiddle,regs,sp,segments,flags,
    returnWord,callerWords,middleIp,queue,cursor,world,inputs,middleOwner,middleRunning,middleReset,
    middleBoundary,middleIdle,middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision,middleMemory⟩ :=
      fullCompile_gc_finish_patch_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap ss floor upper
        fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := (congrFun segments .cs).trans cs
  have middleDs : middle.bus.machine.arch.segments .ds = BitVec.ofNat 16 image.layout.segment := by
    rw [staged.ds,(fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have middleFloor : 16416 ≤ (middle.bus.machine.arch.regs .sp).toNat := by rw [sp]; exact floor
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  let final := fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) middle
  have step := fullCompile_cons_guard_cmp_event_step profiles haltProfile waitProfile compiled codeMiddle middleCs found queue
    (cursor.trans middleIp) middleOwner platform world middleRunning reset middleReset middleBoundary middleIdle middleAck middleDecision middleGrant
  have cmpCore := fullCompile_cons_guard_cmp_returned_core profiles middle compiled codeMiddle middleCs found middleIp
  have cmpCpu := fullCompile_cons_guard_cmp_returned_cpu profiles middle compiled codeMiddle middleCs found middleIp
  obtain ⟨archEquation,queueEquation,regsEquation,segmentsEquation,memoryEquation,ipEquation,worldEquation,inputsEquation⟩ :=
    fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) middle
  obtain ⟨ownerEquation,finalRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,
    finalUnlocked,nmiEquation,trapEquation⟩ := fullImageGc_guard_cmp_returned_control profiles (BitVec.ofNat 16 target) middle
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun segmentsEquation .ds) memoryEquation (congrFun regsEquation .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact dataMiddle offset byte member
  have finalRegs (r : SectorLisp.X86.Reg) := (congrFun regsEquation r).trans (regs r)
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := by rw [regsEquation]; exact sp
  have finalIp : final.bus.machine.arch.ip = BitVec.ofNat 16 (target+4) :=
    ipEquation.trans (by rw [middleIp]; exact BitVec.ofNat_add_ofNat target 4)
  obtain ⟨finalQueue,finalCursor⟩ := fullCompile_cons_guard_cmp_returned_queue profiles middle compiled codeMiddle middleCs found
  have bound := (fullCompile_cons_guard_code compiled codeMiddle middleCs found).1
  have fixed : middle.bus.machine.arch.segments .cs = 0x2000 := by
    rw [middleCs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  rw [fullImageCode_alignment middle.bus.machine target fixed (by omega)] at finalQueue finalCursor
  have finalQueue' : final.bus.machine.prefetch.bytes = (if target % 2 = 0 then [] else [0x72]) := by
    by_cases even : target % 2 = 0 <;> simpa [even] using finalQueue
  have finalCursor' : final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 4 else 5)) := by
    by_cases even : target % 2 = 0 <;> simpa [even] using finalCursor
  have carry := fullCompile_gc_guard_cmp_returned_carry profiles (BitVec.ofNat 16 target) middle compiled dataMiddle middleDs middleFloor
  have finalDirection : final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction := by
    have preserved : final.bus.machine.arch.flags.direction = middle.bus.machine.arch.flags.direction := by
      rw [archEquation,fullImageGc_guard_cmp_arch]
      rfl
    exact preserved.trans (congrArg SectorLisp.X86.Flags.direction flags)
  have finalReturn : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 :=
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
    fullImageConsCpu_steps_trans core (.succ cmpCpu (.zero _)),finalStaged,
    finalRuntime,finalCode,finalData,finalRegs,finalSp,segmentsEquation.trans segments,finalDirection,
    finalReturn,finalCallers,finalIp,carry,finalQueue',finalCursor',worldEquation.trans memoryEquation.symm,
    inputsEquation.trans inputs,ownerEquation.trans middleOwner,finalRunning,resetEquation.trans middleReset,
    boundaryEquation.trans middleBoundary,idleEquation.trans middleIdle,ackEquation.trans middleAck,
    finalUnlocked,nmiEquation.trans middleNmi,trapEquation.trans middleTrap,finalGrant,finalDecision,memoryEquation.trans middleMemory⟩

end SlispCompiler.Correctness
