import SectorLisp.Intel8086.ExecutionData

namespace SectorLisp.Intel8086
namespace ExecutionPhases

/-- A compositional control/bus epoch, not the complete T1..T4 clock model.
Register writeback is composed from the actual typed data action at retirement;
the physical instruction's internal register microsteps are not asserted by
these controller states. Bus ownership, LOCK and device effects are visible
during data, rather than reconstructed only in the final machine expression. -/
inductive Phase where
  | starting | data | boundary

structure State (World : Type) where
  phase : Phase
  bus : BusControl.State
  world : World

def begin {World : Type} (before : BusControl.State) (world : World)
    (raw : RawPrefixes) : State World :=
  { phase := .data
    bus := { before with machine := ExecutionData.beginInstruction before.machine raw }
    world := world }

def refreshed {World : Type} (platform : OperandBus.Platform World)
    (bus : BusControl.State) (world : World) : BusControl.State :=
  { bus with machine :=
      { bus.machine with arch := OperandBus.refresh platform bus.machine.arch world } }

/-- Arbitration and cycles use the actual started machine. A completed bus
response is both a real platform response and the end of a started CPU cycle.
There is no invented world transition on control-only events. -/
inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    State World → List BusAccess.Beat → State World → Prop where
  | refl (state : State World) : Steps platform state [] state
  | control (before middle after : State World) (hold : Bool)
      (event : BusControl.Event) (beats : List BusAccess.Beat)
      (dataPhase : before.phase = .data)
      (control : BusControl.Step before.bus hold event middle.bus none)
      (phase : middle.phase = .data) (sameWorld : middle.world = before.world)
      (rest : Steps platform middle beats after) :
      Steps platform before beats after
  | response (before after : State World) (completed : BusControl.State)
      (world : World) (beat : BusAccess.Beat) (beats : List BusAccess.Beat) (hold : Bool)
      (dataPhase : before.phase = .data)
      (owner : before.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.world beat world)
      (cycle : BusControl.Step before.bus hold .busCycleCompleted completed none)
      (rest : Steps platform
        { phase := .data, bus := refreshed platform completed world, world := world }
        beats after) :
      Steps platform before (beat :: beats) after

def retire {World : Type} (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (original : Machine) (data : State World) (actualArch : ArchitecturalState) : State World :=
  let returned : Machine := Retirement.finishData instruction original
    { data.bus.machine with arch := actualArch } .completed profiles.trapSampling
  let returnedBus : BusControl.State := { data.bus with machine := returned }
  { phase := .boundary, bus := returnedBus, world := data.world }

/-- All data beats are realized in the same visible locked/arbitrated epoch.
The action provides actual decoded instruction results; the trace supplies
actual cycle/world history. These are semantic relations, not a caller's
desired-success endpoint. REP/WAIT/error and global input sampling remain
separate unfinished phases. Prior bus state must match the actual consumed
machine and be idle outside INTA; no fresh arbitrary arbitration state is
created to make an execution possible. -/
inductive Complete {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) :
    Machine → World → List PrefetchBus.Event → List BusAccess.Beat → State World → Prop where
  | execute (original consumed : Machine) (world readWorld : World)
      (parsed : ExecutionData.Parsed platform original consumed world readWorld)
      (prior : BusControl.State) (dataEnd : State World) (actualArch : ArchitecturalState)
      (selected : Option Segment) (beats : List BusAccess.Beat)
      (coherent : prior.machine = consumed)
      (idle : prior.cycleActive = false) (noAcknowledge : prior.acknowledge = none)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : Steps platform (begin prior readWorld parsed.decoded.rawPrefixes) beats dataEnd)
      (action : ExecutionData.Action platform profiles selected parsed.decoded.length
        parsed.decoded.instruction consumed.arch readWorld beats actualArch dataEnd.world) :
      Complete platform profiles original world parsed.events beats
        (retire profiles parsed.decoded.instruction original dataEnd actualArch)

theorem arbitration_preserves_lock {before after : BusControl.State} {hold : Bool}
    {event : BusControl.Event} {cause : Option InterruptControl.Cause}
    (step : BusControl.Step before hold event after cause) :
    after.machine.locked = before.machine.locked := by
  cases step <;> rfl

theorem steps_preserve_lock {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {beats : List BusAccess.Beat}
    (steps : Steps platform before beats after) :
    after.bus.machine.locked = before.bus.machine.locked := by
  induction steps with
  | refl state => rfl
  | control before middle after hold event beats dataPhase control phase sameWorld rest ih =>
      exact ih.trans (arbitration_preserves_lock control)
  | response before after completed world beat beats hold dataPhase owner response cycle rest ih =>
      change after.bus.machine.locked = completed.machine.locked at ih
      exact ih.trans (arbitration_preserves_lock cycle)

theorem lock_active_during_data {World : Type} {platform : OperandBus.Platform World}
    (prior : BusControl.State) (world : World) (raw : RawPrefixes)
    (lockPrefixPresent : ExecutionData.hasLock raw = true)
    {after : State World} {beats : List BusAccess.Beat}
    (steps : Steps platform (begin prior world raw) beats after) :
    after.bus.machine.locked = true := by
  rw [steps_preserve_lock steps]
  exact ExecutionData.prefix_lock_active prior.machine raw lockPrefixPresent

theorem data_lock_blocks_grant {World : Type} {platform : OperandBus.Platform World}
    (prior : BusControl.State) (world : World) (raw : RawPrefixes) (hold : Bool)
    (lockPrefixPresent : ExecutionData.hasLock raw = true)
    {after : State World} {beats : List BusAccess.Beat}
    (steps : Steps platform (begin prior world raw) beats after) :
    BusControl.grantDecision after.bus hold = none :=
  BusControl.locked_no_grant after.bus hold (lock_active_during_data prior world raw lockPrefixPresent steps)

theorem retirement_releases_lock {World : Type} (profiles : ExecutionData.Profiles)
    (instruction : Instruction) (original : Machine) (data : State World)
    (actualArch : ArchitecturalState) :
    (retire profiles instruction original data actualArch).bus.machine.locked = false := by
  simpa only [retire] using
    Retirement.finish_releases_instruction_lock instruction original
      { data.bus.machine with arch := actualArch } .completed profiles.trapSampling

end ExecutionPhases
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ExecutionPhases.arbitration_preserves_lock
#print axioms SectorLisp.Intel8086.ExecutionPhases.steps_preserve_lock
#print axioms SectorLisp.Intel8086.ExecutionPhases.lock_active_during_data
#print axioms SectorLisp.Intel8086.ExecutionPhases.data_lock_blocks_grant
#print axioms SectorLisp.Intel8086.ExecutionPhases.retirement_releases_lock
