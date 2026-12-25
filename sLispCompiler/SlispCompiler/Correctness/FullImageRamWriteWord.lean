import SlispCompiler.Correctness.FullImageGcReturnMoveEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageRamWriteBeats (address : Address) (value : Word) : List BusAccess.Beat :=
  if (BusAccess.Target.memory address).aligned then
    [.writeAlignedWord (.memory address) value]
  else [.writeByte (.memory address) (BusAccess.lowByte value),
    .writeByte (.memory (address+1)) (BusAccess.highByte value)]

/-- Actual word writes follow the RAM platform, including two ordered byte
writes at an odd address. The final memory is derived, not a success premise. -/
theorem fullImageRam_writeWord (memory : Memory) (address : Address) (value : Word) :
    BusAccess.WriteWord BusAccess.ramInterface memory (.memory address) value
      (fullImageRamWriteBeats address value) (SectorLisp.X86.write16 memory address value) := by
  by_cases aligned : (BusAccess.Target.memory address).aligned = true
  · dsimp only [fullImageRamWriteBeats]
    rw [ite_eq_left aligned]
    exact BusAccess.WriteWord.aligned memory _ (.memory address) value aligned
      (BusAccess.RamStep.writeWord memory address value)
  · have odd : (BusAccess.Target.memory address).aligned = false := Bool.eq_false_iff.mpr aligned
    dsimp only [fullImageRamWriteBeats]
    rw [ite_eq_right aligned]
    exact BusAccess.WriteWord.odd memory
      (SectorLisp.X86.storeByte memory address (BusAccess.lowByte value)) _
      (.memory address) value odd (BusAccess.RamStep.writeByte memory address (BusAccess.lowByte value))
      (BusAccess.RamStep.writeByte _ (address+1) (BusAccess.highByte value))

theorem fullImageRam_refreshed_twice (bus : BusControl.State) (first second : Memory) :
    ExecutionPhases.refreshed OperandBus.ramPlatform
      (ExecutionPhases.refreshed OperandBus.ramPlatform bus first) second =
      ExecutionPhases.refreshed OperandBus.ramPlatform bus second := rfl

/-- Each write response is bracketed by its actual started/completed bus
cycle. CPU ownership and no-grant pins suffice to construct both alignments. -/
theorem fullImageRam_write_epoch {before : ExecutionPhases.State Memory} {inputs : Inputs}
    (address : Address) (value : Word) (phase : before.phase = .data)
    (noReset : inputs.reset = false) (owner : before.bus.machine.busOwner = .cpu)
    (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageRamWriteBeats address value))
      (fullImageRamWriteBeats address value)
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus
        (SectorLisp.X86.write16 before.world address value),
        SectorLisp.X86.write16 before.world address value⟩ inputs := by
  by_cases aligned : (BusAccess.Target.memory address).aligned = true
  · simpa [fullImageRamWriteBeats,fullImageGcReadEpochEvents,aligned] using
      (fullImageGcRam_epoch_one phase noReset owner idle noGrant
        (BusAccess.RamStep.writeWord before.world address value))
  · have odd : (BusAccess.Target.memory address).aligned = false := Bool.eq_false_iff.mpr aligned
    let memory := SectorLisp.X86.storeByte before.world address (BusAccess.lowByte value)
    let middle : ExecutionPhases.State Memory :=
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus memory,memory⟩
    have first : EpochInput.Steps OperandBus.ramPlatform before inputs
        [.control .busCycleStarted,.response (.writeByte (.memory address) (BusAccess.lowByte value))]
        [.writeByte (.memory address) (BusAccess.lowByte value)] middle inputs :=
      fullImageGcRam_epoch_one phase noReset owner idle noGrant
        (BusAccess.RamStep.writeByte before.world address (BusAccess.lowByte value))
    have middleGrant : BusControl.grantDecision middle.bus inputs.hold = none := by
      exact noGrant
    have second := fullImageGcRam_epoch_one (before := middle) rfl noReset owner idle middleGrant
      (BusAccess.RamStep.writeByte memory (address+1) (BusAccess.highByte value))
    simpa [fullImageRamWriteBeats,fullImageGcReadEpochEvents,odd,middle,memory,
      fullImageRam_refreshed_twice,SectorLisp.X86.write16,BusAccess.lowByte,BusAccess.highByte] using
      (fullImageGcEpoch_append first second)

end SlispCompiler.Correctness
