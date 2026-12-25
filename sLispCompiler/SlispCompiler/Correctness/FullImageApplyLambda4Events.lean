import SlispCompiler.Correctness.FullImageApplyLambdaMovEvents
import SlispCompiler.Correctness.FullImageApplyDispatchPost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageApplyLambda4Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageApplyLambdaMovReturned true profiles (fullImageQueuedPushDiReturned profiles
    (fullImageApplyLambdaMovReturned false profiles (fullImageXchgFreshReturned profiles before)))

/-- Four genuine RAM/fetch/data/retirement events follow338's actual queued
8B,339's retained57 and341's queued PUSH. One SAME endpoint equals applyLambda4. -/
theorem fullCompile_apply_lambda4_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 338)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageApplyLambda4Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch (fullImageApplyLambda4Returned profiles before).bus.machine.arch ∧
      (fullImageApplyLambda4Returned profiles before).bus.machine.arch = SectorLisp.X86.applyLambda4 before.bus.machine.arch ∧
      (fullImageApplyLambda4Returned profiles before).bus.machine.arch.ip = 344 ∧
      FullImageGcRecursiveEventQuiet before (fullImageApplyLambda4Returned profiles before) := by
  let one := fullImageXchgFreshReturned profiles before
  let two := fullImageApplyLambdaMovReturned false profiles one
  let three := fullImageQueuedPushDiReturned profiles two
  let final := fullImageApplyLambda4Returned profiles before
  have window := fullCompile_applyLambda_originalWindow compiled pre.runtimeWrites (offset := 338) (length := 6) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x97 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment];exact window 0 (by decide)
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have word : fullImageRetCodeWord before.bus.machine = 0x8b97 := by
    change SectorLisp.X86.read16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.prefetch.nextOffset) = 0x8b97
    rw [quiet.cursor,entry,pre.codeSegment]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 338+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 339 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 338) = 0x97 := window 0 (by decide)
    have high : before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 339) = 0x8b := window 1 (by decide)
    rw [low,high];rfl
  have step1 := fullImage_xchg_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform
    quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core1 := fullImage_xchg_fresh_returned_core profiles before quiet.cursor opcode
  have ip1 : one.bus.machine.arch.ip = 339 := by change before.bus.machine.arch.ip+1 = 339;rw [entry];rfl
  have queue1 : one.bus.machine.prefetch.bytes = [0x8b] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes = [0x8b]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry,word];rfl
  have cursor1 : one.bus.machine.prefetch.nextOffset = 340 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset = 340
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,quiet.cursor,entry]
  have runtime1 : RuntimePatchesLoaded image one.bus.machine.arch := pre.runtimeWrites
  have cs1 : one.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have grant1 := fullImage_xchg_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant
  have decision1 := fullImage_xchg_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have step2 := fullCompile_apply_lambda_mov_event_step (before := one) false profiles haltProfile waitProfile compiled runtime1 cs1 queue1 cursor1
    quiet.owner platform rfl rfl quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision1 grant1
  have core2 : SectorLisp.X86.ArchitectureCore.Step one.bus.machine.arch two.bus.machine.arch := by
    rw [fullImage_apply_lambda_mov_returned_arch,fullImage_apply_lambda_mov_arch]
    exact fullCompile_apply_lambda_site_core .tail compiled runtime1 cs1 ip1
  have ip2 : two.bus.machine.arch.ip = 341 := by change one.bus.machine.arch.ip+2 = 341;rw [ip1];rfl
  have queue2 : two.bus.machine.prefetch.bytes = [0x57] := rfl
  have cursor2 : two.bus.machine.prefetch.nextOffset = 342 := rfl
  have runtime2 : RuntimePatchesLoaded image two.bus.machine.arch := runtime1
  have cs2 : two.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := cs1
  have grant2 := fullImage_apply_lambda_mov_returned_noGrant false profiles one rfl grant1
  have decision2 := fullImage_apply_lambda_mov_returned_decision false profiles one quiet.noNmi quiet.noIntr quiet.noTrap
  have step3 := fullImage_queued_push_di_event_step (before := two) profiles haltProfile waitProfile queue2 quiet.owner platform
    rfl rfl quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision2 grant2
  have core3 : SectorLisp.X86.ArchitectureCore.Step two.bus.machine.arch three.bus.machine.arch :=
    fullCompile_apply_lambda_site_core .save compiled runtime2 cs2 ip2
  have ip3 : three.bus.machine.arch.ip = 342 := by change two.bus.machine.arch.ip+1 = 342;rw [ip2];rfl
  have queue3 : three.bus.machine.prefetch.bytes = [] := rfl
  have cursor3 : three.bus.machine.prefetch.nextOffset = 342 := cursor2
  have ss2 : two.bus.machine.arch.segments .ss = 0x7c0 := by
    change before.bus.machine.arch.segments .ss = _
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have memory3 : three.bus.machine.arch.memory =
      (SectorLisp.X86.storeWord two.bus.machine.arch .ss (two.bus.machine.arch.regs .sp-2) (two.bus.machine.arch.regs .di)).memory := rfl
  have upper2 : (two.bus.machine.arch.regs .sp-2).toNat+1 < 32768 := by
    change (before.bus.machine.arch.regs .sp-2).toNat+1 < 32768
    have bound := pre.room.lower;have upper := pre.room.upper
    have offset : (before.bus.machine.arch.regs .sp-2).toNat = (before.bus.machine.arch.regs .sp).toNat-2 :=
      SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 (by omega)
    rw [offset];omega
  have runtime3 : RuntimePatchesLoaded image three.bus.machine.arch := by
    intro offset byte member;rw [memory3]
    exact (runtime2.fullImage_stack_store compiled ss2 upper2) offset byte member
  have cs3 : three.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := cs2
  have grant3 := fullImage_queued_push_di_returned_noGrant profiles two rfl grant2
  have decision3 := fullImage_queued_push_di_returned_decision profiles two quiet.noNmi quiet.noIntr quiet.noTrap
  have step4 := fullCompile_apply_lambda_mov_event_step (before := three) true profiles haltProfile waitProfile compiled runtime3 cs3 queue3 cursor3
    quiet.owner platform rfl rfl quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision3 grant3
  have core4 : SectorLisp.X86.ArchitectureCore.Step three.bus.machine.arch final.bus.machine.arch := by
    change SectorLisp.X86.ArchitectureCore.Step three.bus.machine.arch (fullImageApplyLambdaMovReturned true profiles three).bus.machine.arch
    rw [fullImage_apply_lambda_mov_returned_arch,fullImage_apply_lambda_mov_arch]
    exact fullCompile_apply_lambda_site_core .parameters compiled runtime3 cs3 ip3
  have same : final.bus.machine.arch = SectorLisp.X86.applyLambda4 before.bus.machine.arch := by
    change fullImageApplyLambdaMovArch true (fullImageQueuedPushDiArch
      (fullImageApplyLambdaMovArch false (fullImageGcCallerXchgArch before.bus.machine.arch))) = _
    rw [fullImage_apply_lambda_mov_arch,fullImage_apply_lambda_mov_arch];rfl
  have finalIp : final.bus.machine.arch.ip = 344 := by change three.bus.machine.arch.ip+2 = 344;rw [ip3];rfl
  have finalGrant := fullImage_apply_lambda_mov_returned_noGrant true profiles three rfl grant3
  have finalDecision := fullImage_apply_lambda_mov_returned_decision true profiles three quiet.noNmi quiet.noIntr quiet.noTrap
  have finalQuiet : FullImageGcRecursiveEventQuiet before final := {
    world := rfl,inputs := rfl,queue := rfl,cursor := by change 344 = _;rw [finalIp],owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,
    unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,noGrant := finalGrant,decision := finalDecision }
  exact ⟨_,.next step1 (.next step2 (.next step3 (.next step4 (.refl _)))),
    .succ core1 (.succ core2 (.succ core3 (.succ core4 (.zero _)))),same,finalIp,finalQuiet⟩

end SlispCompiler.Correctness
