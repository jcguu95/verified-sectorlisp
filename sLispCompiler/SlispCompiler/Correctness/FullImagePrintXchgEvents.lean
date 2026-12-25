import SlispCompiler.Correctness.FullImagePrintXchgParse
import SlispCompiler.Correctness.FullImagePrintXchgAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePrintXchgArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  fullImagePrintXchgDataArch auxiliary before

theorem fullImage_print_xchg_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImagePrintXchgArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImagePrintXchgInstruction 2 before := by
  exact fullImage_print_xchg_data_arch auxiliary before

theorem fullImage_print_xchg_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImagePrintXchgDecoded.instruction
      before before.memory [] (fullImagePrintXchgArch auxiliary before) before.memory :=
  fullImage_print_xchg_data_action auxiliary profiles before

def fullImagePrintXchgData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImagePrintXchgConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImagePrintXchgRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePrintXchgDecoded.instruction before.bus.machine
    (fullImagePrintXchgData queued site before)
    (fullImagePrintXchgArch auxiliary before.bus.machine.arch)

def fullImagePrintXchgReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePrintXchgRetired queued profiles site auxiliary before) before.inputs

theorem fullImage_print_xchg_event_step (queued : Bool) {site : Nat} {auxiliary : Bool}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImagePrintXchgBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x87] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImagePrintXchgEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImagePrintXchgReturned queued profiles site auxiliary before)) := by
  let parsed := fullImagePrintXchgParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImagePrintXchgData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImagePrintXchgData,fullImagePrintXchgConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImagePrintXchgRetired queued profiles site auxiliary before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImagePrintXchgData queued site before)
      (fullImagePrintXchgArch auxiliary before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImagePrintXchgDecoded.instruction
          (fullImagePrintXchgData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_print_xchg_action auxiliary profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImagePrintXchgRetired queued profiles site auxiliary before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
