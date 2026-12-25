/- Actual native SUB BP,CX; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternSubParse
import SlispCompiler.Correctness.FullImageInternSubAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageInternSubArch (before : ArchitecturalState) : ArchitecturalState :=
  fullImageInternSubDataArch before

theorem fullImage_intern_sub_arch (before : ArchitecturalState) :
    fullImageInternSubArch before=SectorLisp.X86.RuntimeCore.execute false fullImageInternSubInstruction 2 before := by
  exact fullImage_intern_sub_data_arch before

theorem fullImage_intern_sub_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternSubDecoded.instruction
      before before.memory [] (fullImageInternSubArch before) before.memory :=
  fullImage_intern_sub_data_action profiles before

def fullImageInternSubData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageInternSubConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageInternSubRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageInternSubDecoded.instruction before.bus.machine
    (fullImageInternSubData queued site before)
    (fullImageInternSubArch before.bus.machine.arch)

def fullImageInternSubReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageInternSubRetired queued profiles site before) before.inputs

theorem fullImage_intern_sub_event_step (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageInternSubBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x29] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternSubEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageInternSubReturned queued profiles site before)) := by
  let parsed := fullImageInternSubParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageInternSubData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageInternSubData,fullImageInternSubConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageInternSubRetired queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageInternSubData queued site before)
      (fullImageInternSubArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternSubDecoded.instruction
          (fullImageInternSubData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_intern_sub_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageInternSubRetired queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_sub_event_step
