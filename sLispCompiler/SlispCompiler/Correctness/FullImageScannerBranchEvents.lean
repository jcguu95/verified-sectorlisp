import SlispCompiler.Correctness.FullImageScannerBranchParse
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual scanner branches, including JBE76, fetched events and same machine endpoint.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageScannerBranchArch (displacement : Byte) (kind : FullImageScannerBranchKind) (before : ArchitecturalState) : ArchitecturalState :=
  ControlFlow.conditionalData before kind.condition displacement 2

theorem fullImage_scanner_branch_arch (displacement : Byte) (kind : FullImageScannerBranchKind) (before : ArchitecturalState) :
    fullImageScannerBranchArch displacement kind before=SectorLisp.X86.RuntimeCore.execute false (kind.coreInstruction displacement) 2 before := by
  cases kind <;> cases zero : before.flags.zero <;> cases carry : before.flags.carry <;> cases sign : before.flags.sign
  all_goals simp [fullImageScannerBranchArch,FullImageScannerBranchKind.condition,
    FullImageScannerBranchKind.coreInstruction,FullImageScannerBranchKind.coreCondition,
    ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
    ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.RuntimeCore.execute,
    SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
    SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,SectorLisp.X86.signedByte,zero,carry,sign]

theorem fullImage_scanner_branch_action (displacement : Byte) (kind : FullImageScannerBranchKind) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (kind.decoded displacement).instruction
      before before.memory [] (fullImageScannerBranchArch displacement kind before) before.memory :=
  ExecutionData.Action.conditional kind.condition displacement before before.memory

def fullImageScannerBranchData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageScannerBranchConsumed queued before.bus.machine site} before.bus.machine.arch.memory []
def fullImageScannerBranchRetired (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (kind.decoded displacement).instruction before.bus.machine (fullImageScannerBranchData queued site before)
    (fullImageScannerBranchArch displacement kind before.bus.machine.arch)
def fullImageScannerBranchReturned (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageScannerBranchRetired displacement kind queued profiles site before) before.inputs

theorem fullImage_scanner_branch_event_step (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageScannerBranchBytes displacement kind before.bus.machine site)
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
      (.ordinary (.instruction (fullImageScannerBranchEvents displacement kind queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageScannerBranchReturned displacement kind queued profiles site before)) := by
  let parsed := fullImageScannerBranchParsed displacement kind queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageScannerBranchData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageScannerBranchData,fullImageScannerBranchConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageScannerBranchRetired displacement kind queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageScannerBranchData queued site before)
      (fullImageScannerBranchArch displacement kind before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (kind.decoded displacement).instruction
          (fullImageScannerBranchData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_scanner_branch_action displacement kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageScannerBranchRetired displacement kind queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_scanner_branch_event_step
