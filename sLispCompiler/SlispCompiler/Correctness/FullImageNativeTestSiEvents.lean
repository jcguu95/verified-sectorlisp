import SlispCompiler.Correctness.FullImageNativeTestSiParse
import SlispCompiler.Correctness.FullImageTestSiAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

/- Actual TEST SI; retains the original independent logical auxiliary flag.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeTestSiArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  fullImageTestSiArch auxiliary before

theorem fullImage_native_test_si_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageNativeTestSiArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestSiInstruction 2 before := by
  exact fullImage_test_si_arch auxiliary before

theorem fullImage_native_test_si_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageTestSiDecoded.instruction
      before before.memory [] (fullImageNativeTestSiArch auxiliary before) before.memory :=
  fullImage_test_si_action auxiliary profiles before

def fullImageNativeTestSiData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeTestSiConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageNativeTestSiRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageTestSiDecoded.instruction before.bus.machine
    (fullImageNativeTestSiData queued site before)
    (fullImageNativeTestSiArch auxiliary before.bus.machine.arch)

def fullImageNativeTestSiReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeTestSiRetired queued profiles site auxiliary before) before.inputs

theorem fullImage_native_test_si_event_step (queued : Bool) {site : Nat} {auxiliary : Bool}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeTestSiBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x85] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeTestSiEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeTestSiReturned queued profiles site auxiliary before)) := by
  let parsed := fullImageNativeTestSiParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeTestSiData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeTestSiData,fullImageNativeTestSiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeTestSiRetired queued profiles site auxiliary before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeTestSiData queued site before)
      (fullImageNativeTestSiArch auxiliary before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageTestSiDecoded.instruction
          (fullImageNativeTestSiData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_native_test_si_action auxiliary profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeTestSiRetired queued profiles site auxiliary before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
