import SlispCompiler.Correctness.FullImagePairlisLodsEvents
import SlispCompiler.Correctness.FullImageCallPre

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual next opcode is queued; the next RAM refill is at350. -/
structure FullImagePairlisLodsQuiet (before final : InputControl.State Memory) : Prop where
  world : final.world = final.bus.machine.arch.memory
  inputs : final.inputs = before.inputs
  queue : final.bus.machine.prefetch.bytes = [0xff]
  cursor : final.bus.machine.prefetch.nextOffset = 350
  entry : final.bus.machine.arch.ip = 349
  owner : final.bus.machine.busOwner = .cpu
  running : final.bus.machine.mode = .running
  noReset : final.inputs.reset = false
  previousReset : final.previousReset = false
  boundary : final.phase = .boundary
  idle : final.bus.cycleActive = false
  acknowledge : final.bus.acknowledge = none
  unlocked : final.bus.machine.locked = false
  noNmi : final.bus.machine.pending.nmi = false
  noIntr : final.inputs.intr = false
  noTrap : final.bus.machine.arch.flags.trap = false
  noGrant : BusControl.grantDecision final.bus final.inputs.hold = none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags
    final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext

theorem fullImage_pairlis_lods_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisLodsReturned profiles before).bus
      (fullImagePairlisLodsReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisLodsReturned,InputControl.afterInstruction,
    fullImagePairlisLodsRetired,ExecutionPhases.retire,fullImagePairlisLodsData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageRetFreshConsumed,fullImagePairlisLodsDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_pairlis_lods_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisLodsReturned profiles before).bus.machine.arch.flags
      (fullImagePairlisLodsReturned profiles before).bus.machine.pending
      (fullImagePairlisLodsReturned profiles before).bus.machine.recognition
      (fullImagePairlisLodsReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisLodsReturned,InputControl.afterInstruction,fullImagePairlisLodsRetired,ExecutionPhases.retire,
      fullImagePairlisLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageRetFreshConsumed,
      fullImagePairlisLodsDecoded,fullImagePairlisLodsArch,ExecutionData.advance,
      StringData.finishIteration,StringData.updateIndices,writeAccumulator,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- No source, heap, namespace, spare, code or higher caller bytes are written. -/
theorem fullImage_pairlis_lods_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : ArchitecturalState} {limit reserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) :
    FullImageCallPre image semantic (SectorLisp.X86.pairlisArgument st) limit reserve localEnvironment := by
  have evaluation := SectorLisp.X86.pairlis_argument_eval_memory pre.representation.runtime.evaluation
  have representation := SectorLisp.X86.runtime_spare_readonly_rep pre.representation evaluation rfl rfl
  have sp : (SectorLisp.X86.pairlisArgument st).regs .sp = st.regs .sp := rfl
  have room : SectorLisp.X86.RuntimeStackRoom semantic (SectorLisp.X86.pairlisArgument st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  exact fullImageCallPre_control_frame pre representation room pre.nativeCode pre.runtimeWrites
    pre.patchedRuntime rfl rfl rfl rfl

/-- The actual retained word and all dispatcher controls follow from the
same LODSW endpoint, not from a supplied future execution. -/
theorem fullCompile_pairlis_lods_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 348) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImagePairlisLodsQuiet before (fullImagePairlisLodsReturned profiles before) := by
  have next : before.bus.machine.prefetch.nextOffset = 348 := quiet.cursor.trans entry
  have word := (fullCompile_pairlis_lods_word compiled runtime cs next).2
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queue : (fullImagePairlisLodsReturned profiles before).bus.machine.prefetch.bytes = [0xff] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes = [0xff]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next,word] <;> decide
  have cursor : (fullImagePairlisLodsReturned profiles before).bus.machine.prefetch.nextOffset = 350 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset = 350
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next]
  have ip : (fullImagePairlisLodsReturned profiles before).bus.machine.arch.ip = 349 := by
    rw [fullImage_pairlis_lods_returned_arch]
    change before.bus.machine.arch.ip+1 = 349
    rw [entry];rfl
  have grant := fullImage_pairlis_lods_noGrant profiles before quiet.unlocked quiet.noGrant
  have decision := fullImage_pairlis_lods_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  exact {
    world := rfl,inputs := rfl,queue := queue,cursor := cursor,entry := ip,
    owner := quiet.owner,running := rfl,noReset := quiet.noReset,previousReset := quiet.previousReset,
    boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,noGrant := grant,decision := decision }

/-- Source argument CAR is the actual AX read; SI advances to its cdr field.
The SAME legal event also carries full native/patched/runtime/spare resources. -/
theorem fullCompile_pairlis_lods_source_events {text : String} {image : Image}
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
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    FullImageCallPre image semantic (fullImagePairlisLodsReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr car ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch.regs .si = SectorLisp.X86.encodePtr arguments+2 ∧
    (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisLodsReturned profiles before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
    FullImagePairlisLodsQuiet before (fullImagePairlisLodsReturned profiles before) := by
  obtain ⟨run,core,same⟩ := fullCompile_pairlis_lods_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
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

end SlispCompiler.Correctness
