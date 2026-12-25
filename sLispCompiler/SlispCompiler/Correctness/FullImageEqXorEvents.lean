import SlispCompiler.Correctness.FullImageEqXorParse
import SlispCompiler.Correctness.FullImageEqXorAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEqXorArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  fullImageEqXorDataArch auxiliary before

theorem fullImage_eq_xor_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageEqXorArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageEqXorInstruction 2 before := by
  exact fullImage_eq_xor_data_arch auxiliary before

theorem fullImage_eq_xor_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageEqXorDecoded.instruction
      before before.memory [] (fullImageEqXorArch auxiliary before) before.memory :=
  fullImage_eq_xor_data_action auxiliary profiles before

def fullImageEqXorData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageEqXorConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageEqXorRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEqXorDecoded.instruction before.bus.machine
    (fullImageEqXorData queued site before)
    (fullImageEqXorArch auxiliary before.bus.machine.arch)

def fullImageEqXorReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEqXorRetired queued profiles site auxiliary before) before.inputs

theorem fullImage_eq_xor_event_step (queued : Bool) {site : Nat} {auxiliary : Bool}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageEqXorBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x31] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageEqXorEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageEqXorReturned queued profiles site auxiliary before)) := by
  let parsed := fullImageEqXorParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageEqXorData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageEqXorData,fullImageEqXorConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageEqXorRetired queued profiles site auxiliary before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageEqXorData queued site before)
      (fullImageEqXorArch auxiliary before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageEqXorDecoded.instruction
          (fullImageEqXorData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_eq_xor_action auxiliary profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageEqXorRetired queued profiles site auxiliary before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
