import SlispCompiler.Correctness.FullImageXorAxParse
import SlispCompiler.Correctness.FullImageXorAxAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageXorAxArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  fullImageXorAxDataArch auxiliary before

theorem fullImage_xor_ax_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageXorAxArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageXorAxInstruction 2 before := by
  exact fullImage_xor_ax_data_arch auxiliary before

theorem fullImage_xor_ax_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageXorAxDecoded.instruction
      before before.memory [] (fullImageXorAxArch auxiliary before) before.memory :=
  fullImage_xor_ax_data_action auxiliary profiles before

def fullImageXorAxData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageXorAxConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageXorAxRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageXorAxDecoded.instruction before.bus.machine
    (fullImageXorAxData queued site before)
    (fullImageXorAxArch auxiliary before.bus.machine.arch)

def fullImageXorAxReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageXorAxRetired queued profiles site auxiliary before) before.inputs

theorem fullImage_xor_ax_event_step (queued : Bool) {site : Nat} {auxiliary : Bool}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageXorAxBytes before.bus.machine site)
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
      (.ordinary (.instruction (fullImageXorAxEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageXorAxReturned queued profiles site auxiliary before)) := by
  let parsed := fullImageXorAxParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageXorAxData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageXorAxData,fullImageXorAxConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageXorAxRetired queued profiles site auxiliary before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageXorAxData queued site before)
      (fullImageXorAxArch auxiliary before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageXorAxDecoded.instruction
          (fullImageXorAxData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_xor_ax_action auxiliary profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageXorAxRetired queued profiles site auxiliary before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
