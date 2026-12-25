/- Actual native INC BP; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternIncParse
import SlispCompiler.Correctness.FullImageInternIncAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageInternIncInstruction : SectorLisp.X86.RuntimeCore.Instruction := SectorLisp.X86.internPreparationInstruction .includeNul

def fullImageInternIncArch (before : ArchitecturalState) : ArchitecturalState :=
  fullImageInternIncDataArch before

theorem fullImage_intern_inc_arch (before : ArchitecturalState) :
    fullImageInternIncArch before=SectorLisp.X86.RuntimeCore.execute false fullImageInternIncInstruction 1 before := by
  exact fullImage_intern_inc_data_arch before

theorem fullImage_intern_inc_event_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternIncDecoded.instruction
      before before.memory [] (fullImageInternIncArch before) before.memory :=
  fullImage_intern_inc_action profiles before

def fullImageInternIncData (queued : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageInternIncConsumed queued before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageInternIncRetired (queued : Bool) (profiles : ExecutionData.Profiles) 
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageInternIncDecoded.instruction before.bus.machine
    (fullImageInternIncData queued before)
    (fullImageInternIncArch before.bus.machine.arch)

def fullImageInternIncReturned (queued : Bool) (profiles : ExecutionData.Profiles) 
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageInternIncRetired queued profiles before) before.inputs

theorem fullImage_intern_inc_event_step (queued : Bool)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x45] else [])
    (opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x45) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternIncEvents queued before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImageInternIncReturned queued profiles before)) := by
  let parsed := fullImageInternIncParsed queued before.bus.machine queue opcode owner
  have dataArch : (fullImageInternIncData queued before).bus.machine.arch = before.bus.machine.arch := by
    cases queued
    all_goals simp only [fullImageInternIncData,fullImageInternIncConsumed,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageInternIncRetired queued profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageInternIncData queued before)
      (fullImageInternIncArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternIncDecoded.instruction
          (fullImageInternIncData queued before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_intern_inc_event_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageInternIncRetired queued profiles before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_inc_event_step
