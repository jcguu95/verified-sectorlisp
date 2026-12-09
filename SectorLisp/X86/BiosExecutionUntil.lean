import SectorLisp.X86.BiosExecutionInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Finite actual execution ending at the first interpreter boundary
satisfying halt. BIOS bodies remain actual INT/firmware/IRET chunks;
halt is checked at interpreter boundaries, not arbitrary firmware IPs.
The relation contains no Lisp result, selected token or recursive machine
postcondition. Each CPU step and firmware chunk is the original semantics. -/
inductive BiosExecutionUntil (halt : State → Prop) :
    Nat → State → State → BiosWorld → BiosWorld → List BiosEvent → Prop where
  | done {st : State} {world : BiosWorld} : halt st → BiosExecutionUntil halt 0 st st world world []
  | cpu {n : Nat} {st middle out : State} {world after : BiosWorld} {events : List BiosEvent} :
      ¬halt st → RuntimeCore.Step st middle → BiosExecutionUntil halt n middle out world after events →
      BiosExecutionUntil halt (n+1) st out world after events
  | service {n count : Nat} {st middle out : State} {world next after : BiosWorld}
      {event : BiosEvent} {events : List BiosEvent} :
      ¬halt st → BiosMachineCall count st middle world next event →
      BiosExecutionUntil halt n middle out next after events →
      BiosExecutionUntil halt (count+n) st out world after (event::events)

/-- Erasing only the boundary guards retains the actual raw execution. -/
theorem bios_until_raw {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : BiosExecutionUntil halt count st out world after events) :
    BiosExecution count st out world after events := by
  induction run with
  | done stopped => exact .zero _ _
  | cpu active step tail ih => exact .cpu step ih
  | service active call tail ih => exact .service call ih

/-- Every admitted execution ends at its operational stopping boundary. -/
theorem bios_until_stopped {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : BiosExecutionUntil halt count st out world after events) : halt out := by
  induction run with
  | done stopped => exact stopped
  | cpu active step tail ih => exact ih
  | service active call tail ih => exact ih

/-- A stopped interpreter cannot take another CPU or BIOS step in the same
procedure segment. State/world/events all remain unchanged at that point. -/
theorem bios_until_at_stop {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : BiosExecutionUntil halt count st out world after events) (stopped : halt st) :
    count=0 ∧ st=out ∧ world=after ∧ events=[] := by
  cases run with
  | done already => exact ⟨rfl,rfl,rfl,rfl⟩
  | cpu active step tail => exact False.elim (active stopped)
  | service active call tail => exact False.elim (active stopped)

/-- Boundary guards never replace instructions or firmware with a desired
semantic output. Erasure gives the exact architecture-counted execution. -/
theorem bios_until_steps {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : BiosExecutionUntil halt count st out world after events) :
    ArchitectureCore.Steps count st out := bios_execution_steps (bios_until_raw run)

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_until_raw
#print axioms SectorLisp.X86.bios_until_stopped
#print axioms SectorLisp.X86.bios_until_at_stop
#print axioms SectorLisp.X86.bios_until_steps
