import SlispCompiler.Correctness.FullImageGcGuardTailParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcGuardTailArch (kind : FullImageGcGuardTailKind) (st : ArchitecturalState) : ArchitecturalState :=
  match kind with
  | .branch => ControlFlow.conditionalData st .b 3 2
  | .skip => SectorLisp.X86.setIp st (st.ip+3+3)

theorem fullImageGc_guard_tail_arch (kind : FullImageGcGuardTailKind) (st : ArchitecturalState) :
    fullImageGcGuardTailArch kind st = SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction kind.length st := by
  cases kind with
  | branch =>
      change ControlFlow.conditionalData st .b 3 2 = SectorLisp.X86.execute (.branch .below (SectorLisp.X86.signedByte 3)) 2 st
      cases carry : st.flags.carry <;> simp [carry,SectorLisp.X86.setIp,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
        ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,
        SectorLisp.X86.signedByte]
  | skip => rfl

theorem fullImageGc_guard_tail_action (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none kind.length kind.instruction st st.memory []
      (fullImageGcGuardTailArch kind st) st.memory := by
  cases kind with
  | branch => exact ExecutionData.Action.conditional .b 3 st st.memory
  | skip => exact ExecutionData.Action.jump _ _ _ _ _ _ (JumpBus.Action.nearRelative st st.memory 3)

def fullImageGcGuardTailData (kind : FullImageGcGuardTailKind) (target : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcGuardTailConsumed kind before.bus.machine target }
    before.bus.machine.arch.memory []

def fullImageGcGuardTailRetired (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.instruction before.bus.machine (fullImageGcGuardTailData kind target before)
    (fullImageGcGuardTailArch kind before.bus.machine.arch)

def fullImageGcGuardTailReturned (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcGuardTailRetired kind profiles target before) before.inputs

theorem fullCompile_gc_guard_tail_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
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
  let parsed := fullCompile_gc_guard_tail_parsed kind compiled code cs found queue next owner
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

end SlispCompiler.Correctness
