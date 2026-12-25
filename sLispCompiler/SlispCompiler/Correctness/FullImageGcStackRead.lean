import SlispCompiler.Correctness.FullImageGcRepContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcStackAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp)

def fullImageGcStackWord (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageGcStackAddress st)

/-- Both aligned and odd stack addresses follow the actual RAM bus rules. -/
def fullImageGcStackReadBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  let address := fullImageGcStackAddress st
  if (BusAccess.Target.memory address).aligned then
    [.readAlignedWord (.memory address) (fullImageGcStackWord st)]
  else [.readByte (.memory address) (st.memory address),
    .readByte (.memory (address+1)) (st.memory (address+1))]

def fullImageGcReadEpochEvents (beats : List BusAccess.Beat) : List EpochInput.Event :=
  beats.flatMap (fun beat => [.control .busCycleStarted,.response beat])

theorem fullImageGcStack_readWord (st : ArchitecturalState) :
    BusAccess.ReadWord BusAccess.ramInterface st.memory (StackBus.popTarget st)
      (fullImageGcStackWord st) (fullImageGcStackReadBeats st) st.memory := by
  by_cases aligned : (BusAccess.Target.memory (fullImageGcStackAddress st)).aligned = true
  · dsimp only [fullImageGcStackReadBeats]
    rw [if_pos aligned]
    exact
      (BusAccess.ReadWord.aligned st.memory st.memory
        (.memory (fullImageGcStackAddress st)) (fullImageGcStackWord st) aligned
        (BusAccess.RamStep.readWord st.memory (fullImageGcStackAddress st)))
  · have odd : (BusAccess.Target.memory (fullImageGcStackAddress st)).aligned = false :=
      Bool.eq_false_iff.mpr aligned
    dsimp only [fullImageGcStackReadBeats]
    rw [if_neg aligned]
    exact
      (BusAccess.ReadWord.odd st.memory st.memory st.memory
        (.memory (fullImageGcStackAddress st)) (st.memory (fullImageGcStackAddress st))
        (st.memory (fullImageGcStackAddress st+1)) odd
        (BusAccess.RamStep.readByte st.memory (fullImageGcStackAddress st))
        (BusAccess.RamStep.readByte st.memory (fullImageGcStackAddress st+1)))

theorem fullImageGcReadBeat_epoch {before : ExecutionPhases.State Memory} {inputs : Inputs}
    {beat : BusAccess.Beat}
    (phase : before.phase = .data) (noReset : inputs.reset = false)
    (owner : before.bus.machine.busOwner = .cpu) (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory)
    (response : BusAccess.RamStep before.world beat before.world) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      [.control .busCycleStarted,.response beat] [beat] before inputs := by
  have refresh : ExecutionPhases.refreshed OperandBus.ramPlatform before.bus before.world =
      before.bus := by rw [coherent]; rfl
  have same : (⟨.data,before.bus,before.world⟩ : ExecutionPhases.State Memory) = before := by
    rw [← phase]
  simpa only [refresh,same] using
    (fullImageGcRam_epoch_one phase noReset owner idle noGrant response)

/-- Construct every started/completed stack-read cycle, including the two
byte cycles at an odd address. No expected stack word or bus history is assumed. -/
theorem fullImageGcStack_read_epoch {before : ExecutionPhases.State Memory} {inputs : Inputs}
    (phase : before.phase = .data) (noReset : inputs.reset = false)
    (owner : before.bus.machine.busOwner = .cpu) (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch) before inputs := by
  let st := before.bus.machine.arch
  let address := fullImageGcStackAddress st
  by_cases aligned : (BusAccess.Target.memory address).aligned = true
  · have response : BusAccess.RamStep before.world
        (.readAlignedWord (.memory address) (fullImageGcStackWord st)) before.world := by
      rw [coherent]
      exact BusAccess.RamStep.readWord _ _
    simpa [fullImageGcStackReadBeats,fullImageGcReadEpochEvents,aligned,st,address] using
      (fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent response)
  · have odd : (BusAccess.Target.memory address).aligned = false := Bool.eq_false_iff.mpr aligned
    have low : BusAccess.RamStep before.world (.readByte (.memory address) (st.memory address))
        before.world := by rw [coherent]; exact BusAccess.RamStep.readByte _ _
    have high : BusAccess.RamStep before.world (.readByte (.memory (address+1)) (st.memory (address+1)))
        before.world := by rw [coherent]; exact BusAccess.RamStep.readByte _ _
    have first := fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent low
    have second := fullImageGcReadBeat_epoch phase noReset owner idle noGrant coherent high
    simpa [fullImageGcStackReadBeats,fullImageGcReadEpochEvents,odd,st,address] using
      (fullImageGcEpoch_append first second)

end SlispCompiler.Correctness
