import SlispCompiler.Correctness.FullImageConsGuardTailParse
import SlispCompiler.Correctness.FullImageGcGuardTailContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullCompile_cons_guard_tail_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target)
    (queue : before.bus.machine.prefetch.bytes = if target % 2 = 0 then [] else [kind.opcode])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+kind.offset+(if target % 2 = 0 then 0 else 1)))
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcGuardTailFetchEvents kind before.bus.machine target) [] [] before.inputs))
      (.ordinary (fullImageGcGuardTailReturned kind profiles target before)) := by
  let parsed := fullCompile_cons_guard_tail_parsed kind compiled code cs found queue next owner
  have dataArch : (fullImageGcGuardTailData kind target before).bus.machine.arch = before.bus.machine.arch := by
    cases kind <;> simp only [fullImageGcGuardTailData,fullImageGcGuardTailConsumed] <;> split <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageGcGuardTailRetired kind profiles target before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle
      noAcknowledge none [] (fullImageGcGuardTailData kind target before) (fullImageGcGuardTailArch kind before.bus.machine.arch)
      rfl (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none kind.length kind.instruction
          (fullImageGcGuardTailData kind target before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageGc_guard_tail_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageGcGuardTailRetired kind profiles target before) before.inputs canOperate boundary running decision epoch)

/-- Core decoding uses each actual label6 slice; no label7 alias is assumed. -/
theorem fullCompile_cons_guard_tail_returned_core {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  cases kind with
  | branch =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeConsGuardBranchCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_label6_guardBranch_step (nativeConsGuardBranchLoaded_of_code baseBound bytes code) cs entry
  | skip =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeConsGuardSkipCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_guardSkip_step (nativeConsGuardSkipLoaded_of_code baseBound bytes code) cs entry

/-- The non-taken JC preserves the real queue; skip consumes its retainedE9
or refills afresh, then flushes. Both Core steps and all resource frames refer
to the SAME two-instruction event witness. -/
theorem fullCompile_cons_guard_tail2_event_execution {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target)
    (queue : before.bus.machine.prefetch.bytes = if target % 2 = 0 then [] else [0x72])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+4+(if target % 2 = 0 then 0 else 1)))
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+4))
    (noCarry : before.bus.machine.arch.flags.carry = false)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcGuardTailArch .skip (fullImageGcGuardTailArch .branch before.bus.machine.arch) ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.world = before.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+12) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧
      final.bus.machine.pending.nmi = false ∧ final.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext := by
  let middle := fullImageGcGuardTailReturned .branch profiles target before
  let final := fullImageGcGuardTailReturned .skip profiles target middle
  have branch := fullCompile_cons_guard_tail_event_step (before := before) .branch profiles haltProfile waitProfile
    compiled code cs found queue next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have branchCore := fullCompile_cons_guard_tail_returned_core .branch profiles before compiled code cs found entry
  obtain ⟨regsEquation,segmentsEquation,memoryEquation,flagsEquation,worldEquation,inputsEquation⟩ :=
    fullImageGc_guard_tail_returned_frame .branch profiles target before
  obtain ⟨ownerEquation,middleRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,middleUnlocked,nmiEquation⟩ :=
    fullImageGc_guard_tail_returned_control .branch profiles target before
  obtain ⟨middleQueue,middleCursor⟩ := fullImageGc_guard_branch_returned_queue profiles target before noCarry
  have middleIp := fullImageGc_guard_branch_returned_ip profiles target before entry noCarry
  have middleCode : CodeBytesLoaded image middle.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact code offset byte member
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment :=
    (congrFun segmentsEquation .cs).trans cs
  have middleNext : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+6+(if target % 2 = 0 then 0 else 1)) := by
    by_cases even : target % 2 = 0 <;> simpa [even,Nat.add_assoc] using middleCursor
  have middleReset : middle.inputs.reset = false := by rw [inputsEquation]; exact noReset
  have middleIntr : middle.inputs.intr = false := by rw [inputsEquation]; exact noIntr
  have middleTrap : middle.bus.machine.arch.flags.trap = false := (congrArg (fun flags => flags.trap) flagsEquation).trans noTrap
  have middleGrant := fullImageGc_guard_tail_returned_noGrant .branch profiles target before unlocked noGrant
  have middleDecision := fullImageGc_guard_tail_returned_decision .branch profiles target before noNmi noIntr noTrap
  have skip := fullCompile_cons_guard_tail_event_step (before := middle) .skip profiles haltProfile waitProfile
    compiled middleCode middleCs found middleQueue middleNext (ownerEquation.trans owner) platform
    (worldEquation.trans memoryEquation.symm) middleRunning middleReset (resetEquation.trans previousReset)
    (boundaryEquation.trans boundary) (idleEquation.trans idle) (ackEquation.trans noAcknowledge) middleDecision
  have skipCore := fullCompile_cons_guard_tail_returned_core .skip profiles middle compiled middleCode middleCs found middleIp
  obtain ⟨finalRegs,finalSegments,finalMemory,finalFlags,finalWorld,finalInputs⟩ :=
    fullImageGc_guard_tail_returned_frame .skip profiles target middle
  obtain ⟨finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi⟩ :=
    fullImageGc_guard_tail_returned_control .skip profiles target middle
  obtain ⟨finalQueue,finalCursor⟩ := fullImageGc_guard_skip_returned_queue profiles target middle
  have finalIp := fullImageGc_guard_skip_returned_ip profiles target middle middleIp
  have finalArch : final.bus.machine.arch = fullImageGcGuardTailArch .skip (fullImageGcGuardTailArch .branch before.bus.machine.arch) := by
    rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_returned_arch]
  have finalGrant := fullImageGc_guard_tail_returned_noGrant .skip profiles target middle middleUnlocked middleGrant
  have finalDecision := fullImageGc_guard_tail_returned_decision .skip profiles target middle (nmiEquation.trans noNmi) middleIntr middleTrap
  have finalReturn := (fullImageGc_guard_tail_returned_return_word .skip profiles target middle).trans
    (fullImageGc_guard_tail_returned_return_word .branch profiles target before)
  have finalCallers (offset : Word) := (fullImageGc_guard_tail_returned_stack_word .skip profiles target middle offset).trans
    (fullImageGc_guard_tail_returned_stack_word .branch profiles target before offset)
  exact ⟨final,_,RunControl.Steps.next branch (RunControl.Steps.next skip (.refl _)),
    .succ branchCore (.succ skipCore (.zero _)),finalArch,finalRegs.trans regsEquation,
    finalSegments.trans segmentsEquation,finalMemory.trans memoryEquation,finalFlags.trans flagsEquation,
    finalWorld.trans memoryEquation,finalInputs.trans inputsEquation,finalQueue,finalCursor.trans (by
      change middle.bus.machine.arch.ip+3+3 = BitVec.ofNat 16 (target+12)
      rw [middleIp,BitVec.add_assoc]
      exact (BitVec.ofNat_add_ofNat (target+6) 6).trans (congrArg (BitVec.ofNat 16) (by omega))),
    finalIp,finalReturn,finalCallers,finalOwner.trans (ownerEquation.trans owner),finalRunning,
    finalReset.trans (resetEquation.trans previousReset),finalBoundary.trans (boundaryEquation.trans boundary),
    finalIdle.trans (idleEquation.trans idle),finalAck.trans (ackEquation.trans noAcknowledge),finalUnlocked,
    finalNmi.trans (nmiEquation.trans noNmi),(congrArg (fun flags => flags.trap) finalFlags).trans middleTrap,
    finalGrant,finalDecision⟩

end SlispCompiler.Correctness
