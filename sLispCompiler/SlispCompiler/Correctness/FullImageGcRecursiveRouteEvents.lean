import SlispCompiler.Correctness.FullImageGcRouteSuffixEvents
import SlispCompiler.Correctness.FullImageGcRecursiveDiBranchEvents
import SlispCompiler.Correctness.FullImageGcTargetBodies
import SlispCompiler.Correctness.FullImageFreshGcRecursivePost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The resolved old-route read-only frame also supplies direction of the
common DI branch state: its final relative JMP preserves this flag. -/
theorem fullImageGc_di_after_branch_direction (st : ArchitecturalState) (target : Nat) :
    (fullImageGcDiAfterBranch st target).flags.direction = st.flags.direction :=
  (fullImageGcOldRouteAfter_readonly st target 0).direction

/-- Actual recursive raw304 entry extends the SAME generated-code event
witness, retaining arbitrary staged next and the caller-owned return slot.
The outer raw448 prelude and a successful recursive history are not premises. -/
theorem fullCompile_gc_recursive_routes_staged_event_refinement {text : String} {image : Image}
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
    ∃ target oldTarget freshTarget final events,
      lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
      oldTarget = 249 ∧ freshTarget = 308 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) then 7 else 8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (if decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) then 249 else 308) ∧ final.bus.machine.arch.flags.carry = decide ((final.bus.machine.arch.regs .di).toNat < (final.bus.machine.arch.regs .dx).toNat) ∧
      final.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark ∧
      final.bus.machine.arch.flags.carry = decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) ∧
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
      fullCompile_gc_recursive_di_branch6_staged_event_refinement profiles haltProfile waitProfile compiled runtime cs
        entry fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
        unlocked noGrant noNmi noIntr noTrap heap code data ss rootWord rootBound savedMark returnAddress stackUpper stackBudget
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [arch,fullImageGcDiAfterBranch_segments]; exact cs
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  obtain ⟨oldTarget,freshTarget,final,suffixEvents,oldFound,freshFound,suffixTrace,suffixCore,suffixIp,
    finalQueue,finalCursor,frame⟩ :=
      fullCompile_gc_route_suffix_event_execution profiles haltProfile waitProfile compiled codeMiddle middleCs found
        middleIp queue cursor middleOwner platform world middleRunning reset middleReset middleBoundary middleIdle middleAck
        middleDecision middleUnlocked middleGrant middleNmi intr middleTrap
  have oldTargetEq : oldTarget = 249 := by
    rw [(fullCompile_rawGcLabels compiled).1] at oldFound
    exact Except.ok.inj oldFound.symm
  have freshTargetEq : freshTarget = 308 := by
    rw [(fullCompile_rawGcLabels compiled).2] at freshFound
    exact Except.ok.inj freshFound.symm
  have finalStaged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame staged (congrFun frame.segments .ds) frame.memory (congrFun frame.regs .cx)
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [frame.memory]; exact runtimeMiddle offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [frame.memory]; exact codeMiddle offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [frame.memory]; exact dataMiddle offset byte member
  have finalRegs : final.bus.machine.arch.regs = before.bus.machine.arch.regs := frame.regs.trans regs
  have finalSegments : final.bus.machine.arch.segments = before.bus.machine.arch.segments := by
    rw [frame.segments,arch,fullImageGcDiAfterBranch_segments]
  have finalDirection : final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction := by
    rw [frame.flags,arch,fullImageGc_di_after_branch_direction]
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := by rw [frame.regs]; exact sp
  have flagsCarry : final.bus.machine.arch.flags.carry = middle.bus.machine.arch.flags.carry := congrArg SectorLisp.X86.Flags.carry frame.flags
  have count : 6+(if middle.bus.machine.arch.flags.carry then 1 else 2) =
      (if final.bus.machine.arch.flags.carry then 7 else 8) := by
    rw [flagsCarry]; cases middle.bus.machine.arch.flags.carry <;> rfl
  have finalCore : SectorLisp.X86.ArchitectureCore.Steps (if final.bus.machine.arch.flags.carry then 7 else 8)
      before.bus.machine.arch final.bus.machine.arch := by
    rw [← count]; exact fullImageGcArchitectureCore_steps_trans core suffixCore
  have finalIp : final.bus.machine.arch.ip = BitVec.ofNat 16 (if final.bus.machine.arch.flags.carry then oldTarget else freshTarget) := by
    rw [flagsCarry]; exact suffixIp
  have finalCarry : final.bus.machine.arch.flags.carry = decide ((final.bus.machine.arch.regs .di).toNat < (final.bus.machine.arch.regs .dx).toNat) := by
    rw [flagsCarry,frame.regs]; exact carry
  have finalDi : final.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root :=
    (congrFun finalRegs .di).trans rootWord
  have finalDx : final.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark :=
    (congrFun finalRegs .dx).trans savedMark
  have sourceCarry : final.bus.machine.arch.flags.carry = decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) := by
    rw [finalCarry,finalDi,finalDx]
  rw [sourceCarry] at finalCore finalIp
  rw [oldTargetEq,freshTargetEq] at finalIp
  have finalReturn := frame.returnWord.trans returnWord
  have finalCallers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above upper
    exact (frame.stackWord offset).trans (callerWords offset above upper)
  exact ⟨target,oldTarget,freshTarget,final,_,found,oldFound,freshFound,oldTargetEq,freshTargetEq,RunControl.steps_trans trace suffixTrace,
    finalCore,finalStaged,finalRuntime,finalCode,finalData,finalRegs,finalSegments,finalDirection,finalSp,frame.memory.trans memory,
    frame.world.trans frame.memory.symm,frame.inputs.trans inputs,finalQueue,finalCursor,finalIp,finalCarry,
    finalDi,finalDx,sourceCarry,finalReturn,finalCallers,frame.owner.trans middleOwner,frame.running,frame.reset.trans middleReset,
    frame.phase.trans middleBoundary,frame.idle.trans middleIdle,frame.ack.trans middleAck,frame.unlocked,
    frame.nmi.trans middleNmi,(congrArg SectorLisp.X86.Flags.trap frame.flags).trans middleTrap,frame.grant,frame.decision⟩

/-- The existing recursive entry contract supplies every byte/heap/ABI/return
resource to the SAME actual event witness; continued quiet pins remain explicit. -/
theorem FullImageGcRecursiveEntry.event_routes {text : String} {image : Image}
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
    {fuel : Nat} (stackBudget : FullImageGcRecursiveStackBudget fuel before.bus.machine.arch) :
    ∃ target oldTarget freshTarget final events,
      lookupLabel image.labels 7 = .ok target ∧
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧
      oldTarget = 249 ∧ freshTarget = 308 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) then 7 else 8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (if decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) then 249 else 308) ∧ final.bus.machine.arch.flags.carry = decide ((final.bus.machine.arch.regs .di).toNat < (final.bus.machine.arch.regs .dx).toNat) ∧
      final.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark ∧
      final.bus.machine.arch.flags.carry = decide ((SectorLisp.X86.encodePtr root).toNat < (SectorLisp.X86.encodeCell mark).toNat) ∧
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
  exact fullCompile_gc_recursive_routes_staged_event_refinement profiles haltProfile waitProfile compiled pre.runtimeWrites
    pre.codeSegment pre.ip fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge
    decision unlocked noGrant noNmi noIntr noTrap pre.staged pre.nativeCode pre.dataBytes pre.stackSegment
    pre.rootWord pre.rootBound pre.markWord pre.returnAddress pre.stackUpper stackBudget

end SlispCompiler.Correctness
