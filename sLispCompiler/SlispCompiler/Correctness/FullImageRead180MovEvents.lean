/- Actual MOV DX,BP parsing/event/CPU/control source, preserves true RAM and scheduler; DX now carries pending. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead180MovParse
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def fullImageRead180MovArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.mov (.reg .dx) (.reg .bp)))) ) 2 before

theorem fullImage_read180_mov_arch (before : ArchitecturalState) :
    fullImageRead180MovArch before=SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.mov (.reg .dx) (.reg .bp)))) ) 2 before := rfl

theorem fullImage_read180_mov_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead180MovDecoded).instruction
      before before.memory [] (fullImageRead180MovArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word before (.reg .dx) (.operand (.reg .bp))
      (before.regs .bp) before.memory before.memory before.memory [] []
      (SectorLisp.X86.setReg before .dx (before.regs .bp)) trivial
      (TransferBus.SourceRead.operand (.reg .bp : Operand .word) (before.regs .bp) before.memory before.memory []
        (OperandBus.Read.wordRegister .bp before.memory))
      (OperandBus.Write.wordRegister .dx (before.regs .bp) before.memory))


def fullImageRead180MovData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRead180MovConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageRead180MovRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageRead180MovDecoded).instruction before.bus.machine
    (fullImageRead180MovData queued site before)
    (fullImageRead180MovArch before.bus.machine.arch)

def fullImageRead180MovReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead180MovRetired queued profiles site before) before.inputs

theorem fullImage_read180_mov_event_step (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageRead180MovBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x89] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead180MovEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageRead180MovReturned queued profiles site before)) := by
  let parsed := fullImageRead180MovParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageRead180MovData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageRead180MovData,fullImageRead180MovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageRead180MovRetired queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageRead180MovData queued site before)
      (fullImageRead180MovArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead180MovDecoded).instruction
          (fullImageRead180MovData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_read180_mov_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageRead180MovRetired queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_arch

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_action

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_event_step
