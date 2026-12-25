import SlispCompiler.Correctness.FullImageXchgSiFreshEvents
import SlispCompiler.Correctness.FullImageFreshPopAxEvents
import SlispCompiler.Correctness.FullImageEvalApplyCallEvents
import SlispCompiler.Correctness.FullImageEvalApplyPrefixEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyPrefixReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageEvalApplyCallReturned profiles (fullImageFreshPopAxReturned profiles (fullImageXchgSiFreshReturned profiles before))

/-- Three actual events consume435's odd96,436's aligned58/E8 and437's
queued E8 plus438's96/FF. Actual POP reads the function slot and CALL writes
440 into that same slot. The endpoint is the SAME proved Core/runtime post. -/
theorem fullCompile_eval_apply_prefix_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve mark : Nat}
    {function values localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary (fullImageEvalApplyPrefixReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch ∧
      (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch = SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch ∧
      FullImageApplyEntryPost image semantic before.bus.machine.arch (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch
        limit reserve function values localEnvironment mark ∧
      FullImageGcRecursiveEventQuiet before (fullImageEvalApplyPrefixReturned profiles before) := by
  let one := fullImageXchgSiFreshReturned profiles before
  let two := fullImageFreshPopAxReturned profiles one
  have window := fullCompile_evalApplyPrefix_originalWindow compiled pre.runtimeWrites (offset := 435) (length := 5) (by decide) (by decide)
  have code435 : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 435) = 0x96 := window 0 (by decide)
  have code436 : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 436) = 0x58 := window 1 (by decide)
  have code437 : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 437) = 0xe8 := window 2 (by decide)
  have opcode1 : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x96 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment];exact code435
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have step1 := fullImage_xchg_si_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode1 quiet.owner platform
    quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have ip1 : one.bus.machine.arch.ip = 436 := by change before.bus.machine.arch.ip+1 = 436;rw [entry];rfl
  have queue1 : one.bus.machine.prefetch.bytes = [] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes = []
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have cursor1 : one.bus.machine.prefetch.nextOffset = 436 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset = 436
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have grant1 := fullImage_xchg_si_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant
  have decision1 := fullImage_xchg_si_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have quiet1 : FullImageGcRecursiveEventQuiet before one := {
    world := rfl,inputs := rfl,queue := queue1,cursor := cursor1.trans ip1.symm,
    owner := quiet.owner,running := rfl,noReset := quiet.noReset,previousReset := quiet.previousReset,
    boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,noGrant := grant1,decision := decision1 }
  have opcode2 : one.bus.machine.arch.memory (fullImageRetCodeAddress one.bus.machine) = 0x58 := by
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) one.bus.machine.prefetch.nextOffset) = 0x58
    rw [cursor1,pre.codeSegment];exact code436
  have step2 := fullImage_fresh_pop_ax_event_step profiles haltProfile waitProfile queue1 opcode2 quiet1.owner platform
    quiet1.world quiet1.running quiet1.noReset quiet1.previousReset quiet1.boundary quiet1.idle quiet1.acknowledge quiet1.decision quiet1.noGrant
  have word2 : fullImageRetCodeWord one.bus.machine = 0xe858 := by
    change SectorLisp.X86.read16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) one.bus.machine.prefetch.nextOffset) = 0xe858
    rw [cursor1,pre.codeSegment]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 436+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 437 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    rw [code436,code437];rfl
  have fixed1 : one.bus.machine.arch.segments .cs = 0x2000 := fixed
  have queued2 : two.bus.machine.prefetch.bytes = [0xe8] := by
    change (fullImageRetFreshConsumed one.bus.machine).prefetch.bytes = [0xe8]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed1,cursor1,word2]
    rfl
  have cursor2 : two.bus.machine.prefetch.nextOffset = 438 := by
    change (fullImageRetFreshConsumed one.bus.machine).prefetch.nextOffset = 438
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed1,cursor1]
  have ip2 : two.bus.machine.arch.ip = 437 := by change one.bus.machine.arch.ip+1 = 437;rw [ip1];rfl
  have runtime2 : RuntimePatchesLoaded image two.bus.machine.arch := pre.runtimeWrites
  have cs2 : two.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have grant2 := fullImage_fresh_pop_ax_returned_noGrant profiles one quiet1.unlocked quiet1.noGrant
  have decision2 := fullImage_fresh_pop_ax_returned_decision profiles one quiet1.noNmi quiet1.noIntr quiet1.noTrap
  have step3 := fullCompile_eval_apply_call_event_step (before := two) profiles haltProfile waitProfile compiled runtime2 cs2 queued2 cursor2
    quiet.owner platform rfl rfl quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision2 grant2
  have same : (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch = SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch := rfl
  have core := (fullCompile_eval_apply_prefix_core compiled pre.runtimeWrites pre.codeSegment entry).1
  have post := fullCompile_eval_apply_prefix_entry compiled pre entry savedFunction valuesWord functionBound valuesBound savedMark savedEnvironment upper
  have finalGrant := fullImageEvalApplyCallReturned_noGrant profiles two rfl grant2
  have finalDecision := fullImageEvalApplyCallReturned_decision profiles two quiet.noNmi quiet.noIntr quiet.noTrap
  have finalQuiet : FullImageGcRecursiveEventQuiet before (fullImageEvalApplyPrefixReturned profiles before) := {
    world := rfl,inputs := rfl,queue := rfl,cursor := rfl,owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,
    idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,noNmi := quiet.noNmi,
    noIntr := quiet.noIntr,noTrap := quiet.noTrap,noGrant := finalGrant,decision := finalDecision }
  refine ⟨_,.next step1 (.next step2 (.next step3 (.refl _))),?_,same,?_,finalQuiet⟩
  · rw [same];exact core
  · rw [same];exact post

end SlispCompiler.Correctness
