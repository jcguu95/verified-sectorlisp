import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Read the actual RAM word at any frozen operand address, with both bus alignments. -/
def fullImageRamReadBeats (memory : Memory) (address : Address) : List BusAccess.Beat :=
  if (BusAccess.Target.memory address).aligned then
    [.readAlignedWord (.memory address) (SectorLisp.X86.read16 memory address)]
  else [.readByte (.memory address) (memory address),
    .readByte (.memory (address+1)) (memory (address+1))]

theorem fullImageRam_readWord (memory : Memory) (address : Address) :
    BusAccess.ReadWord BusAccess.ramInterface memory (.memory address)
      (SectorLisp.X86.read16 memory address) (fullImageRamReadBeats memory address) memory := by
  by_cases aligned : (BusAccess.Target.memory address).aligned = true
  · dsimp only [fullImageRamReadBeats]
    rw [if_pos aligned]
    exact
      (BusAccess.ReadWord.aligned memory memory
        (.memory address) (SectorLisp.X86.read16 memory address) aligned
        (BusAccess.RamStep.readWord memory address))
  · have odd : (BusAccess.Target.memory address).aligned = false :=
      Bool.eq_false_iff.mpr aligned
    dsimp only [fullImageRamReadBeats]
    rw [if_neg aligned]
    exact
      (BusAccess.ReadWord.odd memory memory memory
        (.memory address) (memory address)
        (memory (address+1)) odd
        (BusAccess.RamStep.readByte memory address)
        (BusAccess.RamStep.readByte memory (address+1)))

theorem fullImageRam_read_epoch (address : Address) {before : ExecutionPhases.State Memory} {inputs : Inputs}
    (phase : before.phase = .data) (noReset : inputs.reset = false)
    (owner : before.bus.machine.busOwner = .cpu) (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageRamReadBeats before.bus.machine.arch.memory address))
      (fullImageRamReadBeats before.bus.machine.arch.memory address) before inputs := by
  let st := before.bus.machine.arch
  by_cases aligned : (BusAccess.Target.memory address).aligned = true
  · have response : BusAccess.RamStep before.world
        (.readAlignedWord (.memory address) (SectorLisp.X86.read16 st.memory address)) before.world := by
      rw [coherent]
      exact BusAccess.RamStep.readWord _ _
    simpa [fullImageRamReadBeats,fullImageGcReadEpochEvents,aligned,st] using
      (fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent response)
  · have odd : (BusAccess.Target.memory address).aligned = false := Bool.eq_false_iff.mpr aligned
    have low : BusAccess.RamStep before.world (.readByte (.memory address) (st.memory address))
        before.world := by rw [coherent]; exact BusAccess.RamStep.readByte _ _
    have high : BusAccess.RamStep before.world (.readByte (.memory (address+1)) (st.memory (address+1)))
        before.world := by rw [coherent]; exact BusAccess.RamStep.readByte _ _
    have first := fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent low
    have second := fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent high
    simpa [fullImageRamReadBeats,fullImageGcReadEpochEvents,odd,st] using
      (fullImageGcEpoch_append first second)

end SlispCompiler.Correctness
