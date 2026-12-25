import SlispCompiler.Correctness.FullImagePrintGuardTailParse
import SlispCompiler.Correctness.FullImageGcGuardTailContinuation

/- Actual native PRINT guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullCompile_print_guard_tail_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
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
  let parsed := fullCompile_print_guard_tail_parsed kind compiled code cs found queue next owner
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

/-- Core decoding uses each actual label10 slice; no label7 alias is assumed. -/
theorem fullCompile_print_guard_tail_returned_core {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  cases kind with
  | branch =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativePrintGuardBranchCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_label6_guardBranch_step (nativeConsGuardBranchLoaded_of_code baseBound bytes code) cs entry
  | skip =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativePrintGuardSkipCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_guardSkip_step (nativeConsGuardSkipLoaded_of_code baseBound bytes code) cs entry


end SlispCompiler.Correctness
