import SlispCompiler.Correctness.FullImageApplyDispatchAction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageApplyDispatchData (site : SectorLisp.X86.ApplyDispatchSite)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageFreshTwoConsumed before.bus.machine (BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))} before.bus.machine.arch.memory []
def fullImageApplyDispatchRetired (site : SectorLisp.X86.ApplyDispatchSite) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageApplyDispatchDecoded site).instruction before.bus.machine
    (fullImageApplyDispatchData site before) (fullImageApplyDispatchArch site auxiliary before.bus.machine.arch)
def fullImageApplyDispatchReturned (site : SectorLisp.X86.ApplyDispatchSite) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageApplyDispatchRetired site auxiliary profiles before) before.inputs

/-- Both bytes are read from actual patched runtime, not a supplied parse. -/
theorem fullCompile_apply_dispatch_word {text : String} {image : Image} {machine : Machine}
    (site : SectorLisp.X86.ApplyDispatchSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site)) =
      (match site with | .test => 0xc085 | .branch => 0xa979) := by
  have window := fullCompile_applyDispatch_originalWindow compiled runtime
    (offset := SectorLisp.X86.applyDispatchSiteOffset site) (length := 2)
    (by cases site <;> decide) (by cases site <;> decide)
  cases site with
  | test =>
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 334) = 0xc085
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 334+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 335 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 334) = 0x85 := window 0 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 335) = 0xc0 := window 1 (by decide)
    rw [low,high];rfl
  | branch =>
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 336) = 0xa979
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 336+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 337 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 336) = 0x79 := window 0 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 337) = 0xa9 := window 1 (by decide)
    rw [low,high];rfl

def fullCompile_apply_dispatch_parsed {text : String} {image : Image} {machine : Machine}
    (site : SectorLisp.X86.ApplyDispatchSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site)))
      machine.arch.memory machine.arch.memory := by
  have read := fullImage_fresh_two_read true machine _ fresh next owner (by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];cases site <;> decide)
  rw [fullCompile_apply_dispatch_word site compiled runtime cs] at read
  exact {
    events := fullImageFreshTwoEvents true machine (BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))
    bytes := match site with | .test => [0x85,0xc0] | .branch => [0x79,0xa9]
    decoded := fullImageApplyDispatchDecoded site
    actualParse := by cases site <;> rfl
    exhausted := rfl
    read := by cases site <;> exact read }

theorem fullImage_apply_dispatch_returned_arch (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch =
      fullImageApplyDispatchArch site auxiliary before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImageApplyDispatchDecoded site).instruction before.bus.machine
    {(fullImageApplyDispatchData site before).bus.machine with arch := fullImageApplyDispatchArch site auxiliary before.bus.machine.arch}
    .completed profiles.trapSampling

theorem fullImage_apply_dispatch_frame (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (before : ArchitecturalState) :
    SectorLisp.X86.PairlisControlFrame before (fullImageApplyDispatchArch site auxiliary before) := by
  cases site <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_apply_dispatch_returned_noGrant (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageApplyDispatchReturned site auxiliary profiles before).bus
      (fullImageApplyDispatchReturned site auxiliary profiles before).inputs.hold = none := by
  cases site <;> cases sign : before.bus.machine.arch.flags.sign
  all_goals
    simpa [BusControl.grantDecision,fullImageApplyDispatchReturned,InputControl.afterInstruction,
      fullImageApplyDispatchRetired,ExecutionPhases.retire,fullImageApplyDispatchDecoded,Retirement.finishData,
      Retirement.needsQueueReset,fullImageApplyDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,ControlFlow.conditionHolds,Prefetch.reinitialize,unlocked,sign] using noGrant

theorem fullImage_apply_dispatch_returned_decision (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch.flags
      (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.pending
      (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.recognition
      (fullImageApplyDispatchReturned site auxiliary profiles before).inputs.intr = .executeNext := by
  cases site <;> cases sampling : profiles.trapSampling <;> cases sign : before.bus.machine.arch.flags.sign
  all_goals
    simp [fullImageApplyDispatchReturned,InputControl.afterInstruction,fullImageApplyDispatchRetired,
      ExecutionPhases.retire,fullImageApplyDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageApplyDispatchDecoded,fullImageApplyDispatchArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,ExecutionData.advance,ArithmeticBus.flagged,OperandBus.refresh,
      OperandBus.ramPlatform,Arithmetic.testFlags,Arithmetic.logicFlags,SectorLisp.X86.setIp,
      ControlFlow.conditionalData,ControlFlow.conditionHolds,ControlFlow.branchTaken,
      InterruptControl.chooseBoundary,Prefetch.reinitialize,sampling,noNmi,noIntr,noTrap,sign]

theorem fullImage_apply_dispatch_returned_control (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.mode = .running ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).previousReset = before.previousReset ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).phase = before.phase ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.locked = false ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by
  cases site <;> cases sign : before.bus.machine.arch.flags.sign
  all_goals simp [fullImageApplyDispatchReturned,InputControl.afterInstruction,fullImageApplyDispatchRetired,
    ExecutionPhases.retire,fullImageApplyDispatchData,ExecutionPhases.begin,fullImageApplyDispatchDecoded,
    Retirement.finishData,Retirement.needsQueueReset,Retirement.completedMode,ControlFlow.conditionHolds,sign,
    Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed]

/-- SAME actual RAM/refill/retirement endpoint, with an explicit TEST AF choice. -/
theorem fullCompile_apply_dispatch_site_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (site : SectorLisp.X86.ApplyDispatchSite) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine
        (BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))) [] [] before.inputs))
      (.ordinary (fullImageApplyDispatchReturned site auxiliary profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch = SectorLisp.X86.RuntimeCore.execute auxiliary
      (SectorLisp.X86.applyDispatchSiteInstruction site) 2 before.bus.machine.arch ∧
    FullImageGcRecursiveEventQuiet before (fullImageApplyDispatchReturned site auxiliary profiles before) := by
  let parsed := fullCompile_apply_dispatch_parsed site compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImageApplyDispatchRetired site auxiliary profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageApplyDispatchData site before) (fullImageApplyDispatchArch site auxiliary before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (fullImage_apply_dispatch_action site auxiliary profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events [] [] before.inputs))
      (.ordinary (fullImageApplyDispatchReturned site auxiliary profiles before)) := RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageApplyDispatchRetired site auxiliary profiles before) before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_apply_dispatch_returned_arch site auxiliary profiles before).trans
    (fullImage_apply_dispatch_arch site auxiliary before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_apply_dispatch_site_core site auxiliary compiled runtime cs entry
  have grant := fullImage_apply_dispatch_returned_noGrant site auxiliary profiles before quiet.unlocked quiet.noGrant
  have decision := fullImage_apply_dispatch_returned_decision site auxiliary profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have frame := fullImage_apply_dispatch_frame site auxiliary before.bus.machine.arch
  have arch := fullImage_apply_dispatch_returned_arch site auxiliary profiles before
  have queue : (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.prefetch.bytes = [] := by
    cases site <;> cases sign : before.bus.machine.arch.flags.sign
    all_goals simp [fullImageApplyDispatchReturned,InputControl.afterInstruction,fullImageApplyDispatchRetired,
      ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,fullImageApplyDispatchDecoded,
      fullImageApplyDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
      ControlFlow.conditionHolds,sign,Prefetch.reinitialize]
  have cursor : (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.prefetch.nextOffset =
      (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch.ip := by
    cases site <;> cases sign : before.bus.machine.arch.flags.sign
    all_goals simp [fullImageApplyDispatchReturned,InputControl.afterInstruction,fullImageApplyDispatchRetired,
      ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,fullImageApplyDispatchDecoded,
      fullImageApplyDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
      fullImageApplyDispatchArch,ExecutionData.advance,ControlFlow.conditionalData,ControlFlow.branchTaken,
      ControlFlow.conditionHolds,ControlFlow.nextIP,SectorLisp.X86.setIp,sign,Prefetch.reinitialize,
      SectorLisp.X86.applyDispatchSiteOffset] at entry ⊢
    all_goals rw [entry];rfl
  obtain ⟨owner,running,reset,boundary,idle,ack,unlocked,nmi⟩ :=
    fullImage_apply_dispatch_returned_control site auxiliary profiles before
  have postQuiet : FullImageGcRecursiveEventQuiet before (fullImageApplyDispatchReturned site auxiliary profiles before) := {
    world := by rw [arch];exact frame.memory.symm,inputs := rfl,queue := queue,cursor := cursor,owner := owner.trans quiet.owner,running := running,
    noReset := quiet.noReset,previousReset := reset.trans quiet.previousReset,boundary := boundary.trans quiet.boundary,idle := idle.trans quiet.idle,
    acknowledge := ack.trans quiet.acknowledge,unlocked := unlocked,noNmi := nmi.trans quiet.noNmi,noIntr := quiet.noIntr,
    noTrap := by rw [arch];exact frame.trap.trans quiet.noTrap,noGrant := grant,decision := decision }
  exact ⟨run,core,same,postQuiet⟩

end SlispCompiler.Correctness
