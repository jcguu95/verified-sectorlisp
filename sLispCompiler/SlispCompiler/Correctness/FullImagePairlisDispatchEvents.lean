import SlispCompiler.Correctness.FullImagePairlisDispatchAction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisDispatchData (site : SectorLisp.X86.PairlisDispatchSite)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageFreshTwoConsumed before.bus.machine (BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site))} before.bus.machine.arch.memory []
def fullImagePairlisDispatchRetired (site : SectorLisp.X86.PairlisDispatchSite) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImagePairlisDispatchDecoded site).instruction before.bus.machine
    (fullImagePairlisDispatchData site before) (fullImagePairlisDispatchArch site auxiliary before.bus.machine.arch)
def fullImagePairlisDispatchReturned (site : SectorLisp.X86.PairlisDispatchSite) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisDispatchRetired site auxiliary profiles before) before.inputs

/-- Both bytes are read from actual patched runtime, not a supplied parse. -/
theorem fullCompile_pairlis_dispatch_word {text : String} {image : Image} {machine : Machine}
    (site : SectorLisp.X86.PairlisDispatchSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site)) =
      (match site with | .test => 0xff85 | .branch => 0x3874) := by
  have window := fullCompile_pairlisDispatch_originalWindow compiled runtime
    (offset := SectorLisp.X86.pairlisDispatchSiteOffset site) (length := 2)
    (by cases site <;> decide) (by cases site <;> decide)
  cases site with
  | test =>
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 344) = 0xff85
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 344+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 345 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 344) = 0x85 := window 0 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 345) = 0xff := window 1 (by decide)
    rw [low,high];rfl
  | branch =>
    change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 346) = 0x3874
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 346+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 347 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 346) = 0x74 := window 0 (by decide)
    have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 347) = 0x38 := window 1 (by decide)
    rw [low,high];rfl

def fullCompile_pairlis_dispatch_parsed {text : String} {image : Image} {machine : Machine}
    (site : SectorLisp.X86.PairlisDispatchSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site)))
      machine.arch.memory machine.arch.memory := by
  have read := fullImage_fresh_two_read true machine _ fresh next owner (by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];cases site <;> decide)
  rw [fullCompile_pairlis_dispatch_word site compiled runtime cs] at read
  exact {
    events := fullImageFreshTwoEvents true machine (BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site))
    bytes := match site with | .test => [0x85,0xff] | .branch => [0x74,0x38]
    decoded := fullImagePairlisDispatchDecoded site
    actualParse := by cases site <;> rfl
    exhausted := rfl
    read := by cases site <;> exact read }

theorem fullImage_pairlis_dispatch_returned_arch (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch =
      fullImagePairlisDispatchArch site auxiliary before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImagePairlisDispatchDecoded site).instruction before.bus.machine
    {(fullImagePairlisDispatchData site before).bus.machine with arch := fullImagePairlisDispatchArch site auxiliary before.bus.machine.arch}
    .completed profiles.trapSampling

theorem fullImage_pairlis_dispatch_frame (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (before : ArchitecturalState) :
    SectorLisp.X86.PairlisControlFrame before (fullImagePairlisDispatchArch site auxiliary before) := by
  cases site <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_pairlis_dispatch_returned_noGrant (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisDispatchReturned site auxiliary profiles before).bus
      (fullImagePairlisDispatchReturned site auxiliary profiles before).inputs.hold = none := by
  cases site <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals
    simpa [BusControl.grantDecision,fullImagePairlisDispatchReturned,InputControl.afterInstruction,
      fullImagePairlisDispatchRetired,ExecutionPhases.retire,fullImagePairlisDispatchDecoded,Retirement.finishData,
      Retirement.needsQueueReset,fullImagePairlisDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,ControlFlow.conditionHolds,Prefetch.reinitialize,unlocked,zero] using noGrant

theorem fullImage_pairlis_dispatch_returned_decision (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch.flags
      (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.pending
      (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.recognition
      (fullImagePairlisDispatchReturned site auxiliary profiles before).inputs.intr = .executeNext := by
  cases site <;> cases sampling : profiles.trapSampling <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals
    simp [fullImagePairlisDispatchReturned,InputControl.afterInstruction,fullImagePairlisDispatchRetired,
      ExecutionPhases.retire,fullImagePairlisDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImagePairlisDispatchDecoded,fullImagePairlisDispatchArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,ExecutionData.advance,ArithmeticBus.flagged,OperandBus.refresh,
      OperandBus.ramPlatform,Arithmetic.testFlags,Arithmetic.logicFlags,SectorLisp.X86.setIp,
      ControlFlow.conditionalData,ControlFlow.conditionHolds,ControlFlow.branchTaken,
      InterruptControl.chooseBoundary,Prefetch.reinitialize,sampling,noNmi,noIntr,noTrap,zero]

theorem fullImage_pairlis_dispatch_returned_control (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.mode = .running ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).previousReset = before.previousReset ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).phase = before.phase ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.locked = false ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by
  cases site <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals simp [fullImagePairlisDispatchReturned,InputControl.afterInstruction,fullImagePairlisDispatchRetired,
    ExecutionPhases.retire,fullImagePairlisDispatchData,ExecutionPhases.begin,fullImagePairlisDispatchDecoded,
    Retirement.finishData,Retirement.needsQueueReset,Retirement.completedMode,ControlFlow.conditionHolds,zero,
    Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed]

/-- SAME actual RAM/refill/retirement endpoint, with an explicit TEST AF choice. -/
theorem fullCompile_pairlis_dispatch_site_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (site : SectorLisp.X86.PairlisDispatchSite) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site))
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine
        (BitVec.ofNat 16 (SectorLisp.X86.pairlisDispatchSiteOffset site))) [] [] before.inputs))
      (.ordinary (fullImagePairlisDispatchReturned site auxiliary profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch ∧
    (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch = SectorLisp.X86.RuntimeCore.execute auxiliary
      (SectorLisp.X86.pairlisDispatchSiteInstruction site) 2 before.bus.machine.arch ∧
    FullImageGcRecursiveEventQuiet before (fullImagePairlisDispatchReturned site auxiliary profiles before) := by
  let parsed := fullCompile_pairlis_dispatch_parsed site compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImagePairlisDispatchRetired site auxiliary profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImagePairlisDispatchData site before) (fullImagePairlisDispatchArch site auxiliary before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (fullImage_pairlis_dispatch_action site auxiliary profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events [] [] before.inputs))
      (.ordinary (fullImagePairlisDispatchReturned site auxiliary profiles before)) := RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImagePairlisDispatchRetired site auxiliary profiles before) before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_dispatch_returned_arch site auxiliary profiles before).trans
    (fullImage_pairlis_dispatch_arch site auxiliary before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_pairlis_dispatch_site_core site auxiliary compiled runtime cs entry
  have grant := fullImage_pairlis_dispatch_returned_noGrant site auxiliary profiles before quiet.unlocked quiet.noGrant
  have decision := fullImage_pairlis_dispatch_returned_decision site auxiliary profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have frame := fullImage_pairlis_dispatch_frame site auxiliary before.bus.machine.arch
  have arch := fullImage_pairlis_dispatch_returned_arch site auxiliary profiles before
  have queue : (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.prefetch.bytes = [] := by
    cases site <;> cases zero : before.bus.machine.arch.flags.zero
    all_goals simp [fullImagePairlisDispatchReturned,InputControl.afterInstruction,fullImagePairlisDispatchRetired,
      ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,fullImagePairlisDispatchDecoded,
      fullImagePairlisDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
      ControlFlow.conditionHolds,zero,Prefetch.reinitialize]
  have cursor : (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.prefetch.nextOffset =
      (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch.ip := by
    cases site <;> cases zero : before.bus.machine.arch.flags.zero
    all_goals simp [fullImagePairlisDispatchReturned,InputControl.afterInstruction,fullImagePairlisDispatchRetired,
      ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,fullImagePairlisDispatchDecoded,
      fullImagePairlisDispatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
      fullImagePairlisDispatchArch,ExecutionData.advance,ControlFlow.conditionalData,ControlFlow.branchTaken,
      ControlFlow.conditionHolds,ControlFlow.nextIP,SectorLisp.X86.setIp,zero,Prefetch.reinitialize,
      SectorLisp.X86.pairlisDispatchSiteOffset] at entry ⊢
    all_goals rw [entry];rfl
  obtain ⟨owner,running,reset,boundary,idle,ack,unlocked,nmi⟩ :=
    fullImage_pairlis_dispatch_returned_control site auxiliary profiles before
  have postQuiet : FullImageGcRecursiveEventQuiet before (fullImagePairlisDispatchReturned site auxiliary profiles before) := {
    world := by rw [arch];exact frame.memory.symm,inputs := rfl,queue := queue,cursor := cursor,owner := owner.trans quiet.owner,running := running,
    noReset := quiet.noReset,previousReset := reset.trans quiet.previousReset,boundary := boundary.trans quiet.boundary,idle := idle.trans quiet.idle,
    acknowledge := ack.trans quiet.acknowledge,unlocked := unlocked,noNmi := nmi.trans quiet.noNmi,noIntr := quiet.noIntr,
    noTrap := by rw [arch];exact frame.trap.trans quiet.noTrap,noGrant := grant,decision := decision }
  exact ⟨run,core,same,postQuiet⟩

end SlispCompiler.Correctness
