import SlispCompiler.Correctness.FullImageShortBranchParse
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Arbitrary real byte displacement, fetched events and same machine endpoint.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageShortBranchArch (displacement : Byte) (kind : FullImageShortBranchKind) (before : ArchitecturalState) : ArchitecturalState :=
  ControlFlow.conditionalData before kind.condition displacement 2

theorem fullImage_short_branch_arch (displacement : Byte) (kind : FullImageShortBranchKind) (before : ArchitecturalState) :
    fullImageShortBranchArch displacement kind before=SectorLisp.X86.RuntimeCore.execute false (kind.coreInstruction displacement) 2 before := by
  cases kind <;> cases zero : before.flags.zero <;> cases carry : before.flags.carry <;> cases sign : before.flags.sign
  all_goals simp [fullImageShortBranchArch,FullImageShortBranchKind.condition,
    FullImageShortBranchKind.coreInstruction,FullImageShortBranchKind.coreCondition,
    ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
    ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.RuntimeCore.execute,
    SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
    SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,SectorLisp.X86.signedByte,zero,carry,sign]

theorem fullImage_short_branch_action (displacement : Byte) (kind : FullImageShortBranchKind) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (kind.decoded displacement).instruction
      before before.memory [] (fullImageShortBranchArch displacement kind before) before.memory :=
  ExecutionData.Action.conditional kind.condition displacement before before.memory

def fullImageShortBranchData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageShortBranchConsumed queued before.bus.machine site} before.bus.machine.arch.memory []
def fullImageShortBranchRetired (displacement : Byte) (kind : FullImageShortBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (kind.decoded displacement).instruction before.bus.machine (fullImageShortBranchData queued site before)
    (fullImageShortBranchArch displacement kind before.bus.machine.arch)
def fullImageShortBranchReturned (displacement : Byte) (kind : FullImageShortBranchKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (site : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageShortBranchRetired displacement kind queued profiles site before) before.inputs

theorem fullImage_short_branch_event_step (displacement : Byte) (kind : FullImageShortBranchKind) (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageShortBranchBytes displacement kind before.bus.machine site)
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
      (.ordinary (.instruction (fullImageShortBranchEvents displacement kind queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageShortBranchReturned displacement kind queued profiles site before)) := by
  let parsed := fullImageShortBranchParsed displacement kind queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageShortBranchData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageShortBranchData,fullImageShortBranchConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageShortBranchRetired displacement kind queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageShortBranchData queued site before)
      (fullImageShortBranchArch displacement kind before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (kind.decoded displacement).instruction
          (fullImageShortBranchData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_short_branch_action displacement kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageShortBranchRetired displacement kind queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
