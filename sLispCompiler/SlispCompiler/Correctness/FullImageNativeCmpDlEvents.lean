import SlispCompiler.Correctness.FullImageNativeCmpDlParse
import SlispCompiler.Correctness.FullImageCmpAlAction

/- Actual three-byte CMP DL operand read, six flags and real retirement.
aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeCmpDlArch (immediate : Byte) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .byte .cmp (SectorLisp.X86.readByteReg before .dl) immediate before.flags false)) 3

theorem fullImage_native_cmp_dl_arch (immediate : Byte) (before : ArchitecturalState) :
    fullImageNativeCmpDlArch immediate before=SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.aluByte .cmp .dl (.immediate immediate))))) 3 before := by
  unfold fullImageNativeCmpDlArch
  rw [fullImage_cmp_byte_flags]
  rfl

theorem fullImage_native_cmp_dl_action (immediate : Byte) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 (fullImageNativeCmpDlDecoded immediate).instruction
      before before.memory [] (fullImageNativeCmpDlArch immediate before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.compare .byte (.reg .dl) (.immediate immediate) before before.memory before.memory before.memory
      (SectorLisp.X86.readByteReg before .dl) immediate [] [] (OperandBus.Read.byteRegister .dl before.memory) (ArithmeticBus.ReadSource.immediate (width := .byte) immediate before.memory))

def fullImageNativeCmpDlData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeCmpDlConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageNativeCmpDlRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNativeCmpDlDecoded immediate).instruction before.bus.machine
    (fullImageNativeCmpDlData queued site before)
    (fullImageNativeCmpDlArch immediate before.bus.machine.arch)

def fullImageNativeCmpDlReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeCmpDlRetired queued profiles site immediate before) before.inputs

theorem fullImage_native_cmp_dl_event_step (queued : Bool) {site : Nat} {immediate : Byte}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeCmpDlBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x80] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeCmpDlEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeCmpDlReturned queued profiles site immediate before)) := by
  let parsed := fullImageNativeCmpDlParsed queued before.bus.machine site immediate bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeCmpDlData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeCmpDlData,fullImageNativeCmpDlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeCmpDlRetired queued profiles site immediate before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeCmpDlData queued site before)
      (fullImageNativeCmpDlArch immediate before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 3 (fullImageNativeCmpDlDecoded immediate).instruction
          (fullImageNativeCmpDlData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_native_cmp_dl_action immediate profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeCmpDlRetired queued profiles site immediate before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_cmp_dl_arch
#print axioms SlispCompiler.Correctness.fullImage_native_cmp_dl_event_step
