import SectorLisp.X86.BiosExecutionUntil

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A finite actual interpreter prefix before its first stopping boundary.
The final state may already satisfy halt; every preceding interpreter state
must not. CPU and BIOS semantics are unchanged, including actual finite
INT/firmware/IRET witnesses. No Lisp result or successful procedure is stored. -/
inductive BiosExecutionPrefix (halt : State → Prop) :
    Nat → State → State → BiosWorld → BiosWorld → List BiosEvent → Prop where
  | zero (st : State) (world : BiosWorld) : BiosExecutionPrefix halt 0 st st world world []
  | cpu {n : Nat} {st middle out : State} {world after : BiosWorld} {events : List BiosEvent} :
      ¬halt st → RuntimeCore.Step st middle → BiosExecutionPrefix halt n middle out world after events →
      BiosExecutionPrefix halt (n+1) st out world after events
  | service {n count : Nat} {st middle out : State} {world next after : BiosWorld}
      {event : BiosEvent} {events : List BiosEvent} :
      ¬halt st → BiosMachineCall count st middle world next event →
      BiosExecutionPrefix halt n middle out next after events →
      BiosExecutionPrefix halt (count+n) st out world after (event::events)

/-- Erasure retains the same actual instruction/event sequence. -/
theorem bios_prefix_raw {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionPrefix halt count st out world after events) : BiosExecution count st out world after events := by
  induction run with
  | zero st world => exact .zero st world
  | cpu active step tail ih => exact .cpu step ih
  | service active call tail ih => exact .service call ih

theorem bios_prefix_steps {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionPrefix halt count st out world after events) : ArchitectureCore.Steps count st out :=
  bios_execution_steps (bios_prefix_raw run)

/-- One actual interpreter instruction with an operational boundary guard. -/
theorem bios_prefix_cpu_one {halt : State → Prop} {st out : State}
    (active : ¬halt st) (step : RuntimeCore.Step st out) (world : BiosWorld) :
    BiosExecutionPrefix halt 1 st out world world [] := .cpu active step (.zero out world)

/-- One actual finite BIOS chunk; its internal firmware instructions remain
in the witness and its exact architecture count, without interpreter halts. -/
theorem bios_prefix_service_one {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (active : ¬halt st) (call : BiosMachineCall count st out world after event) :
    BiosExecutionPrefix halt count st out world after [event] := by
  simpa only [Nat.add_zero] using BiosExecutionPrefix.service active call (.zero out after)

/-- Prefix composition keeps each intermediate boundary guard and event. -/
theorem bios_prefix_append {halt : State → Prop} {n m : Nat} {st middle out : State}
    {world next after : BiosWorld} {firstEvents secondEvents : List BiosEvent}
    (first : BiosExecutionPrefix halt n st middle world next firstEvents)
    (second : BiosExecutionPrefix halt m middle out next after secondEvents) :
    BiosExecutionPrefix halt (n+m) st out world after (firstEvents++secondEvents) := by
  induction first with
  | zero st world => simpa only [Nat.zero_add,List.nil_append] using second
  | cpu active step tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using BiosExecutionPrefix.cpu active step (ih second)
  | service active call tail ih =>
    simpa only [Nat.add_assoc,List.cons_append] using BiosExecutionPrefix.service active call (ih second)

/-- Prefix composition with a first-stop tail preserves that first stop. -/
theorem bios_prefix_until_append {halt : State → Prop} {n m : Nat} {st middle out : State}
    {world next after : BiosWorld} {firstEvents secondEvents : List BiosEvent}
    (first : BiosExecutionPrefix halt n st middle world next firstEvents)
    (second : BiosExecutionUntil halt m middle out next after secondEvents) :
    BiosExecutionUntil halt (n+m) st out world after (firstEvents++secondEvents) := by
  induction first with
  | zero st world => simpa only [Nat.zero_add,List.nil_append] using second
  | cpu active step tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using BiosExecutionUntil.cpu active step (ih second)
  | service active call tail ih =>
    simpa only [Nat.add_assoc,List.cons_append] using BiosExecutionUntil.service active call (ih second)

/-- A prefix whose final boundary halts is a complete first-stop execution. -/
theorem bios_prefix_stop {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionPrefix halt count st out world after events) (stopped : halt out) :
    BiosExecutionUntil halt count st out world after events := by
  simpa only [Nat.add_zero,List.append_nil] using bios_prefix_until_append run (BiosExecutionUntil.done stopped)

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_prefix_raw
#print axioms SectorLisp.X86.bios_prefix_steps
#print axioms SectorLisp.X86.bios_prefix_cpu_one
#print axioms SectorLisp.X86.bios_prefix_service_one
#print axioms SectorLisp.X86.bios_prefix_append
#print axioms SectorLisp.X86.bios_prefix_until_append
#print axioms SectorLisp.X86.bios_prefix_stop
