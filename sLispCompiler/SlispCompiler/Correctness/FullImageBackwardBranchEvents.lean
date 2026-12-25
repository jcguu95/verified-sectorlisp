import SlispCompiler.Correctness.FullImageBackwardBranchParse
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageBackwardBranchArch (kind : FullImageBackwardBranchKind) (before : ArchitecturalState) : ArchitecturalState :=
  ControlFlow.conditionalData before kind.condition 217 2

theorem fullImage_backward_branch_arch (kind : FullImageBackwardBranchKind) (before : ArchitecturalState) :
    fullImageBackwardBranchArch kind before=SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction 2 before := by
  cases kind
  · change ControlFlow.conditionalData before .e 217 2=SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 217)) 2 before
    cases zero : before.flags.zero <;> simp [zero,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
      ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,SectorLisp.X86.signedByte]
  · change ControlFlow.conditionalData before .b 217 2=SectorLisp.X86.execute (.branch .below (SectorLisp.X86.signedByte 217)) 2 before
    cases carry : before.flags.carry <;> simp [carry,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
      ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,SectorLisp.X86.signedByte]
  · change ControlFlow.conditionalData before .ns 217 2=SectorLisp.X86.execute (.branch .notSign (SectorLisp.X86.signedByte 217)) 2 before
    cases sign : before.flags.sign <;> simp [sign,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
      ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,SectorLisp.X86.signedByte]

theorem fullImage_backward_branch_action (kind : FullImageBackwardBranchKind) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.decoded.instruction
      before before.memory [] (fullImageBackwardBranchArch kind before) before.memory :=
  ExecutionData.Action.conditional kind.condition 217 before before.memory

def fullImageBackwardBranchData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageBackwardBranchConsumed queued before.bus.machine site} before.bus.machine.arch.memory []
def fullImageBackwardBranchRetired (kind : FullImageBackwardBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.decoded.instruction before.bus.machine (fullImageBackwardBranchData queued site before)
    (fullImageBackwardBranchArch kind before.bus.machine.arch)
def fullImageBackwardBranchReturned (kind : FullImageBackwardBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageBackwardBranchRetired kind queued profiles site before) before.inputs

theorem fullImage_backward_branch_event_step (kind : FullImageBackwardBranchKind) (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageBackwardBranchBytes kind before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageBackwardBranchEvents kind queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageBackwardBranchReturned kind queued profiles site before)) := by
  let parsed := fullImageBackwardBranchParsed kind queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageBackwardBranchData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageBackwardBranchData,fullImageBackwardBranchConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageBackwardBranchRetired kind queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageBackwardBranchData queued site before)
      (fullImageBackwardBranchArch kind before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.decoded.instruction
          (fullImageBackwardBranchData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_backward_branch_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageBackwardBranchRetired kind queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
