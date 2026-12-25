import SlispCompiler.Correctness.FullImagePairlisCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Stronger CPU wrappers retain the same actual Pairlis event endpoints,
source allocation and all original common/caller resources. -/

theorem fullCompile_pairlis_dispatch_site_cpu_events {text : String} {image : Image} {before : InputControl.State Memory}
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
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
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
  have core : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImagePairlisDispatchReturned site auxiliary profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_pairlis_dispatch_site_cpu site auxiliary compiled runtime cs entry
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

theorem fullCompile_pairlis_dispatch2_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 344)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisDispatch2Returned auxiliary profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch
        (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.pairlisDispatch auxiliary before.bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch
        limit reserve localEnvironment ∧
      SectorLisp.X86.PairlisControlFrame before.bus.machine.arch
        (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch.ip =
        (if before.bus.machine.arch.regs .di = 0 then 404 else 348) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord
        (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch .ss offset =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisDispatch2Returned auxiliary profiles before) := by
  let one := fullImagePairlisDispatchReturned .test auxiliary profiles before
  let final := fullImagePairlisDispatch2Returned auxiliary profiles before
  obtain ⟨step1,core1,arch1,quiet1⟩ := fullCompile_pairlis_dispatch_site_cpu_events .test auxiliary profiles haltProfile waitProfile
    compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  have firstFrame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch one.bus.machine.arch := by
    rw [fullImage_pairlis_dispatch_returned_arch];exact fullImage_pairlis_dispatch_frame .test auxiliary _
  have firstCommon := fullImageCallPre_readonly_control pre firstFrame
  have ip1 : one.bus.machine.arch.ip = 346 := by
    rw [show one.bus.machine.arch = SectorLisp.X86.pairlisTest auxiliary before.bus.machine.arch from arch1]
    exact SectorLisp.X86.pairlis_test_ip auxiliary entry
  obtain ⟨step2,core2,arch2,quiet2⟩ := fullCompile_pairlis_dispatch_site_cpu_events (before := one) .branch false profiles haltProfile waitProfile
    compiled firstCommon.runtimeWrites firstCommon.codeSegment ip1 platform {quiet1 with inputs := rfl}
  have core : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch :=
    .succ core1 (.succ core2 (.zero _))
  have same : final.bus.machine.arch = SectorLisp.X86.pairlisDispatch auxiliary before.bus.machine.arch :=
    arch2.trans (congrArg (fun st => SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.pairlisDispatchSiteInstruction .branch) 2 st) arch1)
  have frame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [same];exact SectorLisp.X86.pairlis_dispatch_frame auxiliary _
  have common := fullImageCallPre_readonly_control pre frame
  have ip : final.bus.machine.arch.ip = if before.bus.machine.arch.regs .di = 0 then 404 else 348 := by
    rw [same,SectorLisp.X86.pairlis_dispatch_ip auxiliary entry]
    by_cases empty : before.bus.machine.arch.regs .di = 0
    · rw [(SectorLisp.X86.pairlis_test_zero auxiliary _).mpr empty,if_pos empty];rfl
    · have zero : (SectorLisp.X86.pairlisTest auxiliary before.bus.machine.arch).flags.zero = false := by
        cases h : (SectorLisp.X86.pairlisTest auxiliary before.bus.machine.arch).flags.zero
        · rfl
        · exact False.elim (empty ((SectorLisp.X86.pairlis_test_zero auxiliary _).mp h))
      rw [zero,if_neg empty];rfl
  have callers : ∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset
    simp only [SectorLisp.X86.loadWord,frame.memory,frame.segments]
  exact ⟨_,.next step1 (.next step2 (.refl _)),core,same,common,frame,ip,callers,{quiet2 with inputs := rfl}⟩

/-- Semantic NIL parameters select actual EvCadr404, with the original
Pairlis environment result; no fabricated RET is appended. -/

theorem fullCompile_pairlis_lods_cpu_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 348)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xad)
        (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch = SectorLisp.X86.pairlisArgument before.bus.machine.arch := by
  let parsed := fullCompile_pairlis_lods_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImagePairlisLodsData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImagePairlisLodsData before)
    (fullImagePairlisLodsAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
      (fullImagePairlisLodsBeats before.bus.machine.arch) (fullImagePairlisLodsRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePairlisLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_lods_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) := RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisLodsRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_lods_returned_arch profiles before).trans (fullImage_pairlis_lods_arch before.bus.machine.arch)
  have core : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_pairlis_site_cpu .argument false compiled runtime cs entry
  exact ⟨run,core,same⟩

theorem fullCompile_pairlis_lods_source_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {arguments car cdr localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 348)
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments = some (car,cdr))
    (argumentWord : before.bus.machine.arch.regs .si = SectorLisp.X86.encodePtr arguments)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xad)
        (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    FullImageCallPre image semantic (fullImagePairlisLodsReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr car ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch.regs .si = SectorLisp.X86.encodePtr arguments+2 ∧
    (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisLodsReturned profiles before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
    FullImagePairlisLodsQuiet before (fullImagePairlisLodsReturned profiles before) := by
  obtain ⟨run,core,same⟩ := fullCompile_pairlis_lods_cpu_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  have common := fullImage_pairlis_lods_resources pre
  have words := SectorLisp.X86.pairlis_argument_words pre.representation.runtime.evaluation.heap argumentCell argumentWord pre.direction
  have resumed := fullCompile_pairlis_lods_quiet profiles compiled pre.runtimeWrites pre.codeSegment entry quiet
  refine ⟨run,core,?_,?_,?_,?_,resumed⟩
  · rw [same];exact common
  · rw [same];exact words.1
  · rw [same];exact words.2.1
  · intro offset
    rw [same]
    rfl

theorem fullCompile_pairlis_push_cpu_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisLodsQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 350 0xff 0x8b31)
        (fullImageGcReadEpochEvents (fullImagePairlisPushBeats before.bus.machine.arch))
        (fullImagePairlisPushBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisPushReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisPushReturned profiles before).bus.machine.arch ∧
    (fullImagePairlisPushReturned profiles before).bus.machine.arch = gcFresh308After before.bus.machine.arch := by
  let parsed := fullCompile_pairlis_push_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have grant : BusControl.grantDecision (fullImagePairlisPushData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImagePairlisPushData before) before.inputs
      (fullImageGcReadEpochEvents (fullImagePairlisPushBeats before.bus.machine.arch))
      (fullImagePairlisPushBeats before.bus.machine.arch) (fullImagePairlisPushWritten before) before.inputs := by
    simpa [fullImagePairlisPushBeats,fullImageGcReadEpochEvents,fullImagePairlisPushWritten,
      fullImagePairlisPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed] using
      fullImageGc_fresh_push_epoch (before := fullImagePairlisPushData before) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisPushBeats before.bus.machine.arch))
      (fullImagePairlisPushBeats before.bus.machine.arch) (fullImagePairlisPushRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePairlisPushWritten before) (gcFresh308After before.bus.machine.arch) rfl history
      (fullImageGc_fresh_push_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePairlisPushReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisPushRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := fullImage_pairlis_push_returned_arch profiles before
  have core : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisPushReturned profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_pairlis_site_cpu .saveTail false compiled runtime cs quiet.entry
  exact ⟨run,core,same⟩

theorem fullCompile_pairlis_mov_cpu_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (arguments : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b (if arguments then 353 else 351) (fullImagePairlisMovCursor arguments)) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImagePairlisMovFetchEvents arguments before.bus.machine)
        (fullImageGcReadEpochEvents (fullImagePairlisMovBeats arguments before.bus.machine.arch))
        (fullImagePairlisMovBeats arguments before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisMovReturned arguments profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch ∧
    (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch = SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.pairlisSiteInstruction (fullImagePairlisMovSite arguments)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_pairlis_mov_parsed arguments compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have decoded : parsed.decoded = fullImagePairlisMovDecoded arguments := by cases arguments <;> rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by cases arguments <;> rfl
  have decodedLength : parsed.decoded.length = 2 := by cases arguments <;> rfl
  have grant : BusControl.grantDecision (fullImagePairlisMovData arguments before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImagePairlisMovConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImagePairlisMovData arguments before)
    (fullImagePairlisMovAddress arguments before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisMovBeats arguments before.bus.machine.arch))
      (fullImagePairlisMovBeats arguments before.bus.machine.arch) (fullImagePairlisMovRetired arguments profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImagePairlisMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImagePairlisMovBeats arguments before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImagePairlisMovBeats arguments before.bus.machine.arch) (fullImagePairlisMovData arguments before) (fullImagePairlisMovArch arguments before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImagePairlisMovData,fullImagePairlisMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImagePairlisMovConsumed,fullImageGcPairConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_pairlis_mov_action arguments profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePairlisMovReturned arguments profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisMovRetired arguments profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_mov_returned_arch arguments profiles before).trans (fullImage_pairlis_mov_arch arguments before.bus.machine.arch)
  have core : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch := by
    rw [same]
    have length : SectorLisp.X86.pairlisSiteLength (fullImagePairlisMovSite arguments) = 2 := by cases arguments <;> rfl
    simpa only [length] using fullCompile_pairlis_site_cpu (fullImagePairlisMovSite arguments) false compiled runtime cs
      (by cases arguments <;> exact quiet.entry)
  have fetch : parsed.events = fullImagePairlisMovFetchEvents arguments before.bus.machine := by cases arguments <;> rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullCompile_pairlis_prep3_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve ≤ reserve)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisLodsQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisPrep3Returned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch
        (fullImagePairlisPrep3Returned profiles before).bus.machine.arch ∧
      (fullImagePairlisPrep3Returned profiles before).bus.machine.arch =
        fullImagePairlisMovArch true (fullImagePairlisMovArch false (gcFresh308After before.bus.machine.arch)) ∧
      FullImageCallPre image semantic (fullImagePairlisPrep3Returned profiles before).bus.machine.arch
        limit childReserve localEnvironment ∧
      FullImagePairlisQueuedQuiet before (fullImagePairlisPrep3Returned profiles before) 0xe8 355 356 := by
  let first := fullImagePairlisPushReturned profiles before
  let second := fullImagePairlisMovReturned false profiles first
  let final := fullImagePairlisPrep3Returned profiles before
  obtain ⟨run1,core1,arch1⟩ := fullCompile_pairlis_push_cpu_events profiles haltProfile waitProfile compiled
    pre.runtimeWrites pre.codeSegment platform quiet
  have common1 : FullImageCallPre image semantic first.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch1];exact fullImage_pairlis_push_resources compiled pre covered
  have quiet1 := fullImage_pairlis_push_quiet profiles before quiet
  obtain ⟨run2,core2,arch2⟩ := fullCompile_pairlis_mov_cpu_events (before := first) false profiles haltProfile waitProfile
    compiled common1.runtimeWrites common1.codeSegment platform {quiet1 with inputs := rfl}
  have actual2 : second.bus.machine.arch = fullImagePairlisMovArch false first.bus.machine.arch :=
    fullImage_pairlis_mov_returned_arch false profiles first
  have common2 : FullImageCallPre image semantic second.bus.machine.arch limit childReserve localEnvironment := by
    rw [actual2];exact fullImage_pairlis_mov_resources false common1
  have quiet2 := fullImage_pairlis_mov_quiet false profiles first {quiet1 with inputs := rfl}
  obtain ⟨run3,core3,arch3⟩ := fullCompile_pairlis_mov_cpu_events (before := second) true profiles haltProfile waitProfile
    compiled common2.runtimeWrites common2.codeSegment platform {quiet2 with inputs := rfl}
  have actual3 : final.bus.machine.arch = fullImagePairlisMovArch true second.bus.machine.arch :=
    fullImage_pairlis_mov_returned_arch true profiles second
  have common3 : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [actual3];exact fullImage_pairlis_mov_resources true common2
  have quiet3 := fullImage_pairlis_mov_quiet true profiles second {quiet2 with inputs := rfl}
  have same : final.bus.machine.arch =
      fullImagePairlisMovArch true (fullImagePairlisMovArch false (gcFresh308After before.bus.machine.arch)) := by
    rw [actual3,actual2,arch1]
  exact ⟨_,.next run1 (.next run2 (.next run3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),same,common3,
    {quiet3 with inputs := quiet3.inputs.trans (quiet2.inputs.trans quiet1.inputs)}⟩

theorem fullCompile_pairlis_first_cons_call_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve ≤ reserve)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xe8 355 356) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImagePairlisFirstConsCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImagePairlisFirstConsCallBeats before.bus.machine.arch))
        (fullImagePairlisFirstConsCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisFirstConsCallReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch ∧
    FullImageCallPre image semantic (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.ip = 240 ∧
    SectorLisp.X86.loadWord (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch .ss
      ((fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.regs .sp) = 358 ∧
    FullImageGcRecursiveEventQuiet before (fullImagePairlisFirstConsCallReturned profiles before) := by
  have run := fullCompile_pairlis_first_cons_call_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment
    quiet.queue quiet.cursor quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary
    quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_pairlis_first_cons_call_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have common : FullImageCallPre image semantic (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch
      limit childReserve localEnvironment := by
    rw [fullImage_pairlis_first_cons_call_returned_arch]
    exact fullImage_pairlis_first_cons_call_resources compiled pre covered
  obtain ⟨entry,cursor,returnWord⟩ := fullImage_pairlis_first_cons_call_returned_entry profiles before quiet.entry
  exact ⟨run,core,common,entry,returnWord,fullImage_pairlis_first_cons_call_quiet profiles before quiet⟩

theorem fullCompile_pairlis_prep4_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve childReserve : Nat} {parameters arguments p ps q qs localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 4+childReserve ≤ reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments = some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr parameters)
    (argumentField : before.bus.machine.arch.regs .si = SectorLisp.X86.encodePtr arguments+2)
    (argumentCar : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr q)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisLodsQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisPrep4Returned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch
        (fullImagePairlisPrep4Returned profiles before).bus.machine.arch ∧
      (fullImagePairlisPrep4Returned profiles before).bus.machine.arch = fullImagePairlisPrep4Arch before.bus.machine.arch ∧
      FullImagePairlisConsEntryPost image semantic before.bus.machine.arch
        (fullImagePairlisPrep4Returned profiles before).bus.machine.arch limit childReserve p ps q qs localEnvironment ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisPrep4Returned profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstCommon,firstQuiet⟩ :=
    fullCompile_pairlis_prep3_cpu_events profiles haltProfile waitProfile compiled pre (by omega : 2+(2+childReserve) ≤ reserve) platform quiet
  let middle := fullImagePairlisPrep3Returned profiles before
  let final := fullImagePairlisPrep4Returned profiles before
  obtain ⟨lastRun,lastCore,lastCommon,lastEntry,lastReturn,lastQuiet⟩ :=
    fullCompile_pairlis_first_cons_call_cpu_events (before := middle) profiles haltProfile waitProfile compiled firstCommon
      (by omega : 2+childReserve ≤ 2+childReserve) platform {firstQuiet with inputs := rfl}
  have lastArch : final.bus.machine.arch = fullImagePairlisFirstConsCallArch middle.bus.machine.arch :=
    fullImage_pairlis_first_cons_call_returned_arch profiles middle
  have same : final.bus.machine.arch = fullImagePairlisPrep4Arch before.bus.machine.arch := by
    rw [lastArch,firstArch];rfl
  have post : FullImagePairlisConsEntryPost image semantic before.bus.machine.arch final.bus.machine.arch
      limit childReserve p ps q qs localEnvironment := by
    rw [same]
    exact fullImage_pairlis_prep4_source compiled pre covered quiet.entry parameterCell argumentCell parameterWord argumentField argumentCar
  exact ⟨_,RunControl.steps_trans firstRun (.next lastRun (.refl _)),
    fullImageConsCpu_steps_trans firstCore (.succ lastCore (.zero _)),same,post,
    {lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

theorem fullCompile_pairlis_prefix7_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve childReserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344) (covered : 4+childReserve≤reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (floor : 4100≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ allocation : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary allocation) ∧
      SectorLisp.X86.RuntimeCore.Steps 7 before.bus.machine.arch allocation.bus.machine.arch ∧
      FullImagePairlisConsEntryPost image semantic before.bus.machine.arch allocation.bus.machine.arch limit childReserve p ps q qs localEnvironment ∧
      DataBytesLoaded image allocation.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before allocation := by
  obtain ⟨dispatchEvents,dispatchRun,dispatchCore,dispatchArch,dispatchCommon,dispatchFrame,dispatchIp,dispatchWords,dispatchQuiet⟩ :=
    fullCompile_pairlis_dispatch2_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry platform quiet
  let dispatched := fullImagePairlisDispatch2Returned auxiliary profiles before
  have nonzero : before.bus.machine.arch.regs .di≠0 := by
    rw [parameterWord];exact fullImage_pairlis_parameter_nonzero pre.representation.runtime.evaluation.heap parameterCell
  have ip : dispatched.bus.machine.arch.ip=348 := by rw [if_neg nonzero] at dispatchIp;exact dispatchIp
  obtain ⟨lodsRun,lodsCore,lodsCommon,lodsCar,lodsField,lodsWords,lodsQuiet⟩ :=
    fullCompile_pairlis_lods_source_cpu_events (before := dispatched) profiles haltProfile waitProfile compiled dispatchCommon ip argumentCell
      ((congrFun dispatchFrame.registers .si).trans argumentWord) platform {dispatchQuiet with inputs := rfl}
  let loaded := fullImagePairlisLodsReturned profiles dispatched
  have loadedArch : loaded.bus.machine.arch=SectorLisp.X86.pairlisArgument dispatched.bus.machine.arch :=
    (fullImage_pairlis_lods_returned_arch profiles dispatched).trans (fullImage_pairlis_lods_arch dispatched.bus.machine.arch)
  have di : loaded.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters := by
    rw [loadedArch];exact (congrFun dispatchFrame.registers .di).trans parameterWord
  obtain ⟨prepEvents,prepRun,prepCore,prepArch,prepPost,prepQuiet⟩ :=
    fullCompile_pairlis_prep4_cpu_events (before := loaded) profiles haltProfile waitProfile compiled lodsCommon covered parameterCell argumentCell di lodsField lodsCar
      platform {lodsQuiet with inputs := rfl}
  let allocation := fullImagePairlisPrep4Returned profiles loaded
  have sp : loaded.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [loadedArch];exact congrFun dispatchFrame.registers .sp
  have loadedData : DataBytesLoaded image loaded.bus.machine.arch := by
    intro i byte member;rw [loadedArch];change dispatched.bus.machine.arch.memory _=_;rw [dispatchFrame.memory];exact data i byte member
  have ds : loaded.bus.machine.arch.segments .ds=0x7c0 := lodsCommon.representation.runtime.evaluation.heap.ds
  have ss : loaded.bus.machine.arch.segments .ss=0x7c0 := by rw [lodsCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lastData : DataBytesLoaded image allocation.bus.machine.arch := by
    rw [prepArch];exact loadedData.fullImage_pairlis_prep4 compiled ds ss (by rw [sp];exact floor) (by rw [sp];exact pre.room.upper)
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord allocation.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (prepPost.callerWords offset (by rw [sp];exact above) bounded).trans ((lodsWords offset).trans (dispatchWords offset))
  have post : FullImagePairlisConsEntryPost image semantic before.bus.machine.arch allocation.bus.machine.arch limit childReserve p ps q qs localEnvironment :=
    ⟨prepPost.common,prepPost.entry,prepPost.argumentCar,prepPost.parameterCar,prepPost.argumentTail,prepPost.parameterTail,prepPost.returnWord,
      prepPost.stack.trans (congrArg (fun word : Word => word-2-2) sp),callers⟩
  exact ⟨allocation,_,RunControl.steps_trans dispatchRun (RunControl.steps_trans (.next lodsRun (.refl _)) prepRun),
    fullImageConsCpu_steps_trans dispatchCore (fullImageConsCpu_steps_trans (.succ lodsCore (.zero _)) prepCore),post,lastData,
    {prepQuiet with inputs := prepQuiet.inputs.trans (lodsQuiet.inputs.trans dispatchQuiet.inputs)}⟩

theorem fullCompile_pairlis_cons_prep2_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment q : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=358) (argument : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr q)
    (qBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next q)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisConsPrep2Returned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch limit reserve q ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.ip=360 ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .di=before.bus.machine.arch.regs .ax ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr q ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisConsPrep2Returned profiles before) := by
  have window := fullCompile_pairlis_originalWindow compiled pre.runtimeWrites (offset := 358) (length := 2) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x97 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 358=151 by rfl] using window 0 (by decide)
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x92 := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 358+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 359 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide]
    simpa [show SectorLisp.X86.binaryByte 359=146 by rfl] using window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by rw [PrefetchBus.target,quiet.cursor,entry,fixed];decide
  let middle := fullImageXchgFreshReturned profiles before
  let final := fullImagePairlisConsPrep2Returned profiles before
  have run1 := fullImage_xchg_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch :=
    fullCompile_pairlis_site_cpu .binding false compiled pre.runtimeWrites pre.codeSegment entry
  have queue1 : middle.bus.machine.prefetch.bytes=[0x92] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_
    simp only [fullImageRetFreshConsumed,aligned,↓reduceIte,high]
  have cursor1 : middle.bus.machine.prefetch.nextOffset=360 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=360
    rw [quiet.cursor,entry,aligned];rfl
  have entry1 : middle.bus.machine.arch.ip=359 := by change before.bus.machine.arch.ip+1=359;rw [entry];rfl
  have grant1 := fullImage_xchg_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant
  have decision1 := fullImage_xchg_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have run2 := fullImagePairlis_env_xchg_event_step (before := middle) profiles haltProfile waitProfile queue1 platform rfl rfl
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision1
  have core2 : SectorLisp.X86.RuntimeCore.Step middle.bus.machine.arch final.bus.machine.arch :=
    fullCompile_pairlis_env_xchg_returned_cpu profiles middle compiled pre.runtimeWrites pre.codeSegment entry1
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve q :=
    pre.argument_frame rfl rfl rfl rfl rfl rfl rfl argument qBound
  have ip : final.bus.machine.arch.ip=360 := by change before.bus.machine.arch.ip+1+1=360;rw [entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := rfl,inputs := rfl,queue := rfl,cursor := cursor1.trans ip.symm,owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,
    acknowledge := quiet.acknowledge,unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_pairlis_env_xchg_queued_returned_noGrant profiles middle rfl grant1,
    decision := fullImage_pairlis_env_xchg_queued_returned_decision profiles middle quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,RunControl.Steps.next run1 (.next run2 (.refl _)),.succ core1 (.succ core2 (.zero _)),common,ip,rfl,rfl,argument,rfl,rfl,rfl,fun _ => rfl,resumed⟩

theorem fullCompile_pairlis_second_cons_call_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) (entry : before.bus.machine.arch.ip=360)
    (data : DataBytesLoaded image before.bus.machine.arch) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImagePairlisSecondConsCallReturned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch ∧
      (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.ip=240 ∧
      SectorLisp.X86.loadWord (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch .ss
        ((fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.regs .sp)=363 ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisSecondConsCallReturned profiles before) := by
  have run := fullCompile_pairlis_second_cons_call_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment
    quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_pairlis_second_cons_call_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have common : FullImageCallPre image semantic (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment :=
    fullImage_pairlis_second_cons_call_common compiled pre covered
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨ds,ss,by rw [offset];omega,by rw [offset];have := pre.room.upper;omega⟩
  obtain ⟨runtime,native,lastData⟩ := fullCompile_pairlis_second_cons_call_returned_byte_views profiles before compiled pre.runtimeWrites pre.nativeCode data layout (by rw [offset];omega)
  obtain ⟨ip,cursor,returnWord⟩ := fullImage_pairlis_second_cons_call_returned_entry profiles before entry
  have resumed : FullImageGcRecursiveEventQuiet before (fullImagePairlisSecondConsCallReturned profiles before) := {
    world := rfl,inputs := rfl,queue := rfl,cursor := cursor.trans ip.symm,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImagePairlisSecondConsCallReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImagePairlisSecondConsCallReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,lastData,ip,returnWord,resumed⟩

theorem fullCompile_pairlis_restore_environment_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {oldEnvironment newEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve oldEnvironment)
    (entry : before.bus.machine.arch.ip=363) (result : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr newEnvironment)
    (bound : SectorLisp.X86.PtrInHeap semantic.eval.data.next newEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImagePairlisEnvXchgFreshReturned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch limit reserve newEnvironment ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.ip=364 ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisEnvXchgFreshReturned profiles before) := by
  have window := fullCompile_pairlis_originalWindow compiled pre.runtimeWrites (offset := 363) (length := 1) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x92 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 363=146 by rfl] using window 0 (by decide)
  have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  let final := fullImagePairlisEnvXchgFreshReturned profiles before
  have run := fullImage_pairlis_env_xchg_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_pairlis_env_xchg_fresh_returned_cpu profiles before quiet.cursor opcode
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve newEnvironment :=
    pre.argument_frame rfl rfl rfl rfl rfl rfl rfl result bound
  have ip : final.bus.machine.arch.ip=364 := by change before.bus.machine.arch.ip+1=364;rw [entry];rfl
  have queue : final.bus.machine.prefetch.bytes=[] := by change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[];simp [fullImageRetFreshConsumed,aligned]
  have cursor : final.bus.machine.prefetch.nextOffset=364 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=364
    rw [quiet.cursor,entry,aligned];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := rfl,inputs := rfl,queue := queue,cursor := cursor.trans ip.symm,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_pairlis_env_xchg_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_pairlis_env_xchg_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,ip,rfl,rfl,rfl,fun _ => rfl,resumed⟩

/-- Actual364 POP DI reads savedps from SS:SP; aligned fetch retains the real
365EB opcode and cursor366 for the repeat jump. -/

theorem fullCompile_pairlis_restore_tail_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=364) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageFreshPopDiReturned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageFreshPopDiReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImageFreshPopDiReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before (fullImageFreshPopDiReturned profiles before) 0xeb 365 366 := by
  have window := fullCompile_pairlis_originalWindow compiled pre.runtimeWrites (offset := 364) (length := 2) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5f := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 364=95 by rfl] using window 0 (by decide)
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0xeb := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 364+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 365 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide]
    simpa [show SectorLisp.X86.binaryByte 365=235 by rfl] using window 1 (by decide)
  let final := fullImageFreshPopDiReturned profiles before
  have run := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_pairlis_restore_tail_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := fullImage_pairlis_pop_resources pre upper
  have queue : final.bus.machine.prefetch.bytes=[0xeb] := by change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_;simp [fullImageRetFreshConsumed,aligned,high]
  have cursor : final.bus.machine.prefetch.nextOffset=366 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=366
    rw [quiet.cursor,entry,aligned];rfl
  have ip : final.bus.machine.arch.ip=365 := by change before.bus.machine.arch.ip+1=365;rw [entry];rfl
  have resumed : FullImagePairlisQueuedQuiet before final 0xeb 365 366 := {
    world := rfl,inputs := rfl,queue := queue,cursor := cursor,entry := ip,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_fresh_pop_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_fresh_pop_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,rfl,rfl,rfl,rfl,fun _ => rfl,resumed⟩

theorem fullCompile_pairlis_repeat_continuation_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xeb 365 366) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImagePairlisRepeatReturned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePairlisRepeatReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisRepeatReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
      (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.ip=344 ∧
      (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisRepeatReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisRepeatReturned profiles before) := by
  let final := fullImagePairlisRepeatReturned profiles before
  obtain ⟨ip,queue,cursor,regs,segments,memory,flags⟩ := fullImage_pairlis_repeat_returned_frame profiles before quiet.entry
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment :=
    pre.argument_frame memory segments (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx)
      (congrArg SectorLisp.X86.Flags.direction flags) ((congrFun regs .dx).trans pre.environmentWord) pre.environmentBound
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := rfl, inputs := rfl, queue := queue, cursor := cursor.trans ip.symm,
    running := rfl, unlocked := rfl,
    owner := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.owner,
    noReset := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noReset,
    previousReset := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.previousReset,
    boundary := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.boundary,
    idle := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.idle,
    acknowledge := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.acknowledge,
    noNmi := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noNmi,
    noIntr := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noIntr,
    noTrap := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noTrap,
    noGrant := fullImage_pairlis_repeat_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_pairlis_repeat_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord
    rw [memory,segments]
  exact ⟨_,fullCompile_pairlis_repeat_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet,
    fullCompile_pairlis_repeat_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment quiet.entry,common,ip,regs,memory,words,resumed⟩

/-- One shared three-event witness restores the second Cons result at363,
reads the real saved parameter tail at364, and repeats at344. -/

theorem fullCompile_pairlis_round_tail3_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {oldEnvironment newEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve oldEnvironment)
    (entry : before.bus.machine.arch.ip=363) (result : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr newEnvironment)
    (bound : SectorLisp.X86.PtrInHeap semantic.eval.data.next newEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve newEnvironment ∧
      final.bus.machine.arch.ip=344 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr oldEnvironment ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨firstEvent,firstRun,firstCore,firstCommon,firstIp,firstAx,firstSp,firstSi,firstWords,firstQuiet⟩ :=
    fullCompile_pairlis_restore_environment_cpu_events profiles haltProfile waitProfile compiled pre entry result bound platform quiet
  let first := fullImagePairlisEnvXchgFreshReturned profiles before
  obtain ⟨secondEvent,secondRun,secondCore,secondCommon,secondDi,secondSp,secondAx,secondSi,secondWords,secondQuiet⟩ :=
    fullCompile_pairlis_restore_tail_cpu_events profiles haltProfile waitProfile compiled firstCommon firstIp
      (by rw [firstSp];exact upper) platform {firstQuiet with inputs := rfl}
  let second := fullImageFreshPopDiReturned profiles first
  obtain ⟨thirdEvent,thirdRun,thirdCore,thirdCommon,thirdIp,thirdRegs,thirdMemory,thirdWords,thirdQuiet⟩ :=
    fullCompile_pairlis_repeat_continuation_cpu_events profiles haltProfile waitProfile compiled secondCommon platform {secondQuiet with inputs := rfl}
  let final := fullImagePairlisRepeatReturned profiles second
  have runs : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
      [firstEvent,secondEvent,thirdEvent] (.ordinary final) :=
    RunControl.Steps.next firstRun (RunControl.Steps.next secondRun (RunControl.Steps.next thirdRun (RunControl.Steps.refl _)))
  have cores : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    SectorLisp.X86.RuntimeCore.Steps.succ firstCore (SectorLisp.X86.RuntimeCore.Steps.succ secondCore
      (SectorLisp.X86.RuntimeCore.Steps.succ thirdCore (SectorLisp.X86.RuntimeCore.Steps.zero _)))
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [congrFun thirdRegs .di,secondDi,firstSp,firstWords]
  exact ⟨final,_,runs,cores,thirdCommon,thirdIp,((congrFun thirdRegs .ax).trans secondAx).trans (firstAx.trans pre.environmentWord),di,
    ((congrFun thirdRegs .si).trans secondSi).trans firstSi,((congrFun thirdRegs .sp).trans secondSp).trans (congrArg (fun sp : Word => sp+2) firstSp),
    thirdMemory,fun offset => (thirdWords offset).trans ((secondWords offset).trans (firstWords offset)),
    {thirdQuiet with inputs := thirdQuiet.inputs.trans (secondQuiet.inputs.trans firstQuiet.inputs)}⟩

theorem fullCompile_pairlis_round41_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve firstReserve secondReserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344) (covered : 4+firstReserve≤reserve) (secondCovered : 2+secondReserve≤firstReserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤firstReserve) (secondNativeReserve : 15904≤secondReserve)
    (capacity : semantic.eval.data.next+2<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 41 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
        final.bus.machine.arch limit secondReserve (.cell (semantic.eval.data.next+1)) ∧
      final.bus.machine.arch.ip=344 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr ps ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨allocation,prefixEvents,prefixRun,prefixCore,prefixPost,prefixData,prefixQuiet⟩ :=
    fullCompile_pairlis_prefix7_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry covered parameterCell argumentCell parameterWord argumentWord
      data (by have := pre.room.lower;omega) platform quiet
  have hp : SectorLisp.X86.PtrInHeap semantic.eval.data.next p := by
    cases parameters with
    | atom symbol => cases parameterCell
    | cell a => exact (pre.representation.runtime.evaluation.heap.children a p ps parameterCell).1
  have hq : SectorLisp.X86.PtrInHeap semantic.eval.data.next q := by
    cases arguments with
    | atom symbol => cases argumentCell
    | cell a => exact (pre.representation.runtime.evaluation.heap.children a q qs argumentCell).1
  have lower : 4≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have d1 : (before.bus.machine.arch.regs .sp-(2 : Word)).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have d2 : (before.bus.machine.arch.regs .sp-(2 : Word)-(2 : Word)).toNat=(before.bus.machine.arch.regs .sp-(2 : Word)).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 (by rw [d1];omega)
  have allocationNat : (allocation.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [prefixPost.stack];change (before.bus.machine.arch.regs .sp-(2 : Word)-(2 : Word)).toNat=_;rw [d2,d1];omega
  have allocationHigh : (allocation.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [allocationNat];have := pre.room.upper;omega
  obtain ⟨returned,firstEvents,firstRun,firstCore,firstCommon,firstIp,firstAx,firstDi,firstSi,firstSp,firstData,firstWords,firstQuiet⟩ :=
    fullCompile_native_cons14_source_cpu_events (before := allocation) profiles haltProfile waitProfile compiled prefixPost.common prefixData prefixPost.entry
      nativeReserve (by omega) staticBound prefixPost.parameterCar prefixPost.argumentCar hp hq allocationHigh platform {prefixQuiet with inputs := rfl}
  obtain ⟨prepEvents,prepRun,prepCore,prepCommon,prepIp,prepAx,prepDi,prepDx,prepSi,prepSp,prepMemory,prepWords,prepQuiet⟩ :=
    fullCompile_pairlis_cons_prep2_cpu_events (before := returned) profiles haltProfile waitProfile compiled firstCommon
      (firstIp.trans prefixPost.returnWord) firstDi
      (SectorLisp.X86.ptrInHeap_mono (show semantic.eval.data.next≤(AssemblyConcrete.runtimeAlloc semantic p q).eval.data.next by change semantic.eval.data.next≤semantic.eval.data.next+1;omega) hq)
      platform {firstQuiet with inputs := rfl}
  let prepared := fullImagePairlisConsPrep2Returned profiles returned
  have prepData : DataBytesLoaded image prepared.bus.machine.arch := by intro i byte member;rw [prepMemory];exact firstData i byte member
  obtain ⟨callEvent,callRun,callCore,callCommon,callData,callIp,callReturn,callQuiet⟩ :=
    fullCompile_pairlis_second_cons_call_cpu_events (before := prepared) profiles haltProfile waitProfile compiled prepCommon secondCovered prepIp prepData
      (by change 4098≤((fullImagePairlisConsPrep2Returned profiles returned).bus.machine.arch.regs .sp).toNat;have := prepCommon.room.lower;omega) platform {prepQuiet with inputs := rfl}
  let called := fullImagePairlisSecondConsCallReturned profiles prepared
  have callSp : called.bus.machine.arch.regs .sp=allocation.bus.machine.arch.regs .sp := by
    change prepared.bus.machine.arch.regs .sp-2=allocation.bus.machine.arch.regs .sp
    rw [prepSp,firstSp];exact BitVec.add_sub_cancel _ _
  have prepNat : (prepared.bus.machine.arch.regs .sp).toNat=(allocation.bus.machine.arch.regs .sp).toNat+2 := by
    rw [prepSp,firstSp];change (allocation.bus.machine.arch.regs .sp+(2 : Word)).toNat=_
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  have callAx : called.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr localEnvironment :=
    (show called.bus.machine.arch.regs .ax=prepared.bus.machine.arch.regs .ax by rfl).trans (prepAx.trans firstCommon.environmentWord)
  have callDi : called.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next :=
    (show called.bus.machine.arch.regs .di=prepared.bus.machine.arch.regs .di by rfl).trans (prepDi.trans firstAx)
  have callSi : called.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs :=
    (show called.bus.machine.arch.regs .si=prepared.bus.machine.arch.regs .si by rfl).trans (prepSi.trans (firstSi.trans prefixPost.argumentTail))
  have ss : prepared.bus.machine.arch.segments .ss=0x7c0 := by rw [prepCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have callWords (offset : Word) (above : (prepared.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord called.bus.machine.arch .ss offset=SectorLisp.X86.loadWord prepared.bus.machine.arch .ss offset :=
    fullImage_pairlis_second_cons_call_caller_word ss (by have := prepCommon.room.lower;omega) prepCommon.room.upper above bounded
  obtain ⟨restored,secondEvents,secondRun,secondCore,secondCommon,secondIp,secondAx,secondDi,secondSi,secondSp,secondData,secondWords,secondQuiet⟩ :=
    fullCompile_native_cons14_source_cpu_events (before := called) (p := .cell semantic.eval.data.next) (q := localEnvironment)
      profiles haltProfile waitProfile compiled callCommon callData callIp secondNativeReserve capacity
      (by change image.initialHeap.size≤semantic.eval.data.next+1;omega) callDi callAx
      (by change semantic.eval.data.next<semantic.eval.data.next+1;omega)
      (SectorLisp.X86.ptrInHeap_mono (show semantic.eval.data.next≤(AssemblyConcrete.runtimeAlloc semantic p q).eval.data.next by change semantic.eval.data.next≤semantic.eval.data.next+1;omega) pre.environmentBound)
      (by rw [callSp];exact allocationHigh) platform {callQuiet with inputs := rfl}
  have restoredSp : restored.bus.machine.arch.regs .sp=allocation.bus.machine.arch.regs .sp+2 := secondSp.trans (congrArg (fun word : Word => word+2) callSp)
  have restoredNat : (restored.bus.machine.arch.regs .sp).toNat=(allocation.bus.machine.arch.regs .sp).toNat+2 := by
    rw [restoredSp];change (allocation.bus.machine.arch.regs .sp+(2 : Word)).toNat=_
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  obtain ⟨final,tailEvents,tailRun,tailCore,tailCommon,tailIp,tailAx,tailDi,tailSi,tailSp,tailMemory,tailWords,tailQuiet⟩ :=
    fullCompile_pairlis_round_tail3_cpu_events (newEnvironment := .cell (semantic.eval.data.next+1)) profiles haltProfile waitProfile compiled secondCommon
      (secondIp.trans callReturn) secondAx (by change semantic.eval.data.next+1<semantic.eval.data.next+2;omega)
      (by rw [restoredNat,allocationNat];have := pre.room.upper;omega) platform {secondQuiet with inputs := rfl}
  have saved : SectorLisp.X86.loadWord restored.bus.machine.arch .ss (restored.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr ps := by
    rw [secondWords _ (by rw [restoredNat,allocationNat];have := pre.room.upper;omega),callWords _ (by rw [restoredNat,prepNat];omega) (by rw [restoredNat,allocationNat];have := pre.room.upper;omega),prepWords]
    rw [firstWords _ (by rw [restoredNat,allocationNat];have := pre.room.upper;omega),restoredSp]
    exact prefixPost.parameterTail
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [tailSp,restoredSp,prefixPost.stack,BitVec.sub_sub]
    change (before.bus.machine.arch.regs .sp-(4 : Word))+(2 : Word)+(2 : Word)=before.bus.machine.arch.regs .sp
    rw [BitVec.add_assoc];exact BitVec.sub_add_cancel _ _
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (tailWords offset).trans ((secondWords offset bounded).trans ((callWords offset (by rw [prepNat,allocationNat];omega) bounded).trans
      ((prepWords offset).trans ((firstWords offset bounded).trans (prefixPost.callerWords offset above bounded)))))
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [tailMemory];exact secondData i byte member
  exact ⟨final,_,RunControl.steps_trans prefixRun (RunControl.steps_trans firstRun (RunControl.steps_trans prepRun
      (RunControl.steps_trans (.next callRun (.refl _)) (RunControl.steps_trans secondRun tailRun)))),
    fullImageConsCpu_steps_trans prefixCore (fullImageConsCpu_steps_trans firstCore (fullImageConsCpu_steps_trans prepCore
      (fullImageConsCpu_steps_trans (.succ callCore (.zero _)) (fullImageConsCpu_steps_trans secondCore tailCore)))),
    tailCommon,tailIp,tailAx,tailDi.trans saved,tailSi.trans (secondSi.trans callSi),stack,callers,loaded,
    {tailQuiet with inputs := tailQuiet.inputs.trans (secondQuiet.inputs.trans (callQuiet.inputs.trans (prepQuiet.inputs.trans (firstQuiet.inputs.trans prefixQuiet.inputs))))}⟩

theorem fullCompile_pairlis_round41_uniform_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤reserve)
    (capacity : semantic.eval.data.next+2<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 41 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
        final.bus.machine.arch limit reserve (.cell (semantic.eval.data.next+1)) ∧
      final.bus.machine.arch.ip=344 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr ps ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,steps,core,common,ip,ax,di,si,sp,words,loaded,resumed⟩ :=
    fullCompile_pairlis_round41_cpu_events (firstReserve := reserve-4) (secondReserve := reserve-6)
      auxiliary profiles haltProfile waitProfile compiled pre entry (by omega) (by omega) parameterCell argumentCell parameterWord argumentWord data
      (by omega) (by omega) capacity staticBound platform quiet
  exact ⟨final,events,steps,core,pre.recover_pairlis_room common sp,ip,ax,di,si,sp,words,loaded,resumed⟩

theorem fullCompile_pairlis_finite_uniform_cpu_events {text : String} {image : Image}
    {source out : Lisp.State} {parameters arguments localEnvironment result : Ptr} {rounds : Nat}
    (run : AssemblyLisp.PairlisCount source parameters arguments localEnvironment out result rounds)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit baseReserve : Nat}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (sourceEq : semantic.eval.data=source)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit baseReserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344)
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤baseReserve)
    (capacity : out.next<8192) (staticBound : image.initialHeap.size≤source.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (fullImagePairlisInstructionCount rounds) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result ∧
      final.bus.machine.arch.ip=404 ∧ final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  induction run generalizing semantic before with
  | nil source arguments localEnvironment =>
    obtain ⟨events,steps,core,same,common,frame,ip,words,resumed⟩ :=
      fullCompile_pairlis_dispatch2_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry platform quiet
    let final := fullImagePairlisDispatch2Returned auxiliary profiles before
    have zero : before.bus.machine.arch.regs .di=0 := by simpa [SectorLisp.X86.encodePtr] using parameterWord
    have projected : AssemblyConcrete.runtimePairlis semantic source=semantic := by rw [← sourceEq];rfl
    have finalCommon : FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic source) final.bus.machine.arch limit baseReserve localEnvironment := by
      rw [projected];simpa only [Nat.mul_zero,Nat.zero_add] using common
    have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [frame.memory];exact data i byte member
    exact ⟨final,events,steps,core,finalCommon,by rw [if_pos zero] at ip;exact ip,finalCommon.environmentWord,
      congrFun frame.registers .sp,fun offset _ _ => words offset,finalData,resumed⟩
  | @binding source out parameters arguments localEnvironment p ps q qs result rounds parameterCell argumentCell tail ih =>
    have frontier := AssemblyLisp.pairlis_count_frontier tail
    have currentCapacity : semantic.eval.data.next+2<8192 := by rw [sourceEq];change out.next=source.next+2+2*rounds at frontier;omega
    obtain ⟨middle,roundEvents,roundRun,roundCore,roundCommon,roundIp,roundAx,roundDi,roundSi,roundSp,roundWords,roundData,roundQuiet⟩ :=
      fullCompile_pairlis_round41_uniform_cpu_events
        auxiliary profiles haltProfile waitProfile compiled pre entry
        (by rw [sourceEq];exact parameterCell) (by rw [sourceEq];exact argumentCell) parameterWord argumentWord data
        nativeReserve currentCapacity (by rw [sourceEq];exact staticBound) platform quiet
    let updated := AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment
    have updatedEq : updated.eval.data=Lisp.alloc (Lisp.alloc source p q) (.cell source.next) localEnvironment := by
      change Lisp.alloc (Lisp.alloc semantic.eval.data p q) (.cell semantic.eval.data.next) localEnvironment=_
      rw [sourceEq]
    obtain ⟨final,tailEvents,tailRun,tailCore,tailCommon,tailIp,tailDx,tailSp,tailWords,tailData,tailQuiet⟩ :=
      ih (semantic := updated) (before := middle) updatedEq (by simpa only [updated,sourceEq] using roundCommon) roundIp roundDi roundSi roundData capacity
        (by change image.initialHeap.size≤source.next+2;omega) {roundQuiet with inputs := rfl}
    have projected : AssemblyConcrete.runtimePairlis updated out=AssemblyConcrete.runtimePairlis semantic out := rfl
    have finalCommon : FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result := by
      rw [← projected];exact tailCommon
    have core : SectorLisp.X86.RuntimeCore.Steps (fullImagePairlisInstructionCount (rounds+1)) before.bus.machine.arch final.bus.machine.arch := by
      have combined := fullImageConsCpu_steps_trans roundCore tailCore
      simpa only [fullImagePairlisInstructionCount,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using combined
    exact ⟨final,_,RunControl.steps_trans roundRun tailRun,core,finalCommon,tailIp,tailDx,tailSp.trans roundSp,
      fun offset above bounded => (tailWords offset (by rw [roundSp];exact above) bounded).trans (roundWords offset above bounded),
      tailData,{tailQuiet with inputs := tailQuiet.inputs.trans roundQuiet.inputs}⟩

/-- The original finite Pairlis semantics supplies its count; the caller
needs only the fixed resource and final heap capacity premises. -/

theorem fullCompile_pairlis_semantics_uniform_cpu_events {text : String} {image : Image}
    {source out : Lisp.State} {parameters arguments localEnvironment result : Ptr}
    (run : AssemblyLisp.Pairlis source parameters arguments localEnvironment out result)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit baseReserve : Nat}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (sourceEq : semantic.eval.data=source)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit baseReserve localEnvironment)
    (entry : before.bus.machine.arch.ip=344)
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤baseReserve)
    (capacity : out.next<8192) (staticBound : image.initialHeap.size≤source.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rounds, ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (fullImagePairlisInstructionCount rounds) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit baseReserve result ∧
      final.bus.machine.arch.ip=404 ∧ final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics run
  obtain ⟨final,events,post⟩ := fullCompile_pairlis_finite_uniform_cpu_events counted auxiliary profiles haltProfile waitProfile
    compiled sourceEq pre entry parameterWord argumentWord data nativeReserve capacity staticBound platform quiet
  exact ⟨rounds,final,events,post⟩
end SlispCompiler.Correctness
