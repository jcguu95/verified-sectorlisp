import SlispCompiler.Correctness.FullImageNativeAboveBranchParse
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeAboveBranchArch (kind : FullImageNativeAboveBranchKind) (before : ArchitecturalState) : ArchitecturalState :=
  ControlFlow.conditionalData before kind.condition 3 2

theorem fullImage_native_above_branch_arch (kind : FullImageNativeAboveBranchKind) (before : ArchitecturalState) :
    fullImageNativeAboveBranchArch kind before=SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction 2 before := by
  cases kind
  change ControlFlow.conditionalData before .a 3 2=SectorLisp.X86.execute (.branch .above (SectorLisp.X86.signedByte 3)) 2 before
  cases carry : before.flags.carry <;> cases zero : before.flags.zero <;>
    simp [carry,zero,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
      ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,SectorLisp.X86.signedByte]

theorem fullImage_native_above_branch_action (kind : FullImageNativeAboveBranchKind) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.decoded.instruction
      before before.memory [] (fullImageNativeAboveBranchArch kind before) before.memory :=
  ExecutionData.Action.conditional kind.condition 3 before before.memory

def fullImageNativeAboveBranchData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageNativeAboveBranchConsumed queued before.bus.machine site} before.bus.machine.arch.memory []
def fullImageNativeAboveBranchRetired (kind : FullImageNativeAboveBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.decoded.instruction before.bus.machine (fullImageNativeAboveBranchData queued site before)
    (fullImageNativeAboveBranchArch kind before.bus.machine.arch)
def fullImageNativeAboveBranchReturned (kind : FullImageNativeAboveBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeAboveBranchRetired kind queued profiles site before) before.inputs

theorem fullImage_native_above_branch_event_step (kind : FullImageNativeAboveBranchKind) (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeAboveBranchBytes kind before.bus.machine site)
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
      (.ordinary (.instruction (fullImageNativeAboveBranchEvents kind queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeAboveBranchReturned kind queued profiles site before)) := by
  let parsed := fullImageNativeAboveBranchParsed kind queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeAboveBranchData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeAboveBranchData,fullImageNativeAboveBranchConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeAboveBranchRetired kind queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeAboveBranchData queued site before)
      (fullImageNativeAboveBranchArch kind before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.decoded.instruction
          (fullImageNativeAboveBranchData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_native_above_branch_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeAboveBranchRetired kind queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_above_branch_arch
#print axioms SlispCompiler.Correctness.fullImage_native_above_branch_action
#print axioms SlispCompiler.Correctness.fullImage_native_above_branch_event_step
