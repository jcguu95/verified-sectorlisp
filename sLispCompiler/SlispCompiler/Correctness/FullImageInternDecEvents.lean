/- Actual native DEC DI; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternDecParse
import SlispCompiler.Correctness.FullImageInternDecAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageInternDecInstruction : SectorLisp.X86.RuntimeCore.Instruction := (.base (.decWord .di))

def fullImageInternDecArch (before : ArchitecturalState) : ArchitecturalState :=
  fullImageInternDecDataArch before

theorem fullImage_intern_dec_arch (before : ArchitecturalState) :
    fullImageInternDecArch before=SectorLisp.X86.RuntimeCore.execute false fullImageInternDecInstruction 1 before := by
  exact fullImage_intern_dec_data_arch before

theorem fullImage_intern_dec_event_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternDecDecoded.instruction
      before before.memory [] (fullImageInternDecArch before) before.memory :=
  fullImage_intern_dec_action profiles before

def fullImageInternDecData (queued : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageInternDecConsumed queued before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageInternDecRetired (queued : Bool) (profiles : ExecutionData.Profiles) 
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageInternDecDecoded.instruction before.bus.machine
    (fullImageInternDecData queued before)
    (fullImageInternDecArch before.bus.machine.arch)

def fullImageInternDecReturned (queued : Bool) (profiles : ExecutionData.Profiles) 
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageInternDecRetired queued profiles before) before.inputs

theorem fullImage_intern_dec_event_step (queued : Bool)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x4f] else [])
    (opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x4f) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternDecEvents queued before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImageInternDecReturned queued profiles before)) := by
  let parsed := fullImageInternDecParsed queued before.bus.machine queue opcode owner
  have dataArch : (fullImageInternDecData queued before).bus.machine.arch = before.bus.machine.arch := by
    cases queued
    all_goals simp only [fullImageInternDecData,fullImageInternDecConsumed,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageInternDecRetired queued profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageInternDecData queued before)
      (fullImageInternDecArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternDecDecoded.instruction
          (fullImageInternDecData queued before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_intern_dec_event_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageInternDecRetired queued profiles before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_dec_event_step
