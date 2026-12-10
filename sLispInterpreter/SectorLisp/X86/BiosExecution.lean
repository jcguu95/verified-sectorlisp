import SectorLisp.X86.BiosEnvironment
import SectorLisp.X86.ArchitectureCore

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Observable service kinds must match the actual software interrupt vector.
AH and request/result words are checked by BiosService, not by this predicate. -/
def BiosVectorMatches (vector : Byte) : BiosEvent → Prop
  | .keyboard _ => vector=BitVec.ofNat 8 0x16
  | .teletype _ => vector=BitVec.ofNat 8 0x10

/-- One external BIOS observation attached to a real INT/firmware/IRET path.
Firmware execution and saved-frame/register preservation are not invented:
actual Steps and the actual decoded IRET are premises. The service relation
itself grants no general CPU or memory preservation. This is an observation
relation for an explicitly selected environment, not a physical BIOS proof. -/
inductive BiosMachineCall : Nat → State → State → BiosWorld → BiosWorld → BiosEvent → Prop where
  | run {before exited : State} {world after : BiosWorld} {event : BiosEvent}
      {vector : Byte} {image : Word} {firmwareCount : Nat}
      (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
      (valid : FlagsImage before.flags image)
      (firmware : ArchitectureCore.Steps firmwareCount (interruptData before vector 2 image) exited)
      (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1))
      (service : BiosService (interruptData before vector 2 image) exited world after event)
      (compatible : BiosVectorMatches vector event) :
      BiosMachineCall (firmwareCount+2) before (iretData exited) world after event

private theorem bios_execution_architecture_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

/-- Erasing a service annotation leaves all actual architecture instructions,
including the INT and the IRET, with their exact instruction count. -/
theorem bios_machine_call_steps {count : Nat} {before out : State} {world after : BiosWorld}
    {event : BiosEvent} (call : BiosMachineCall count before out world after event) :
    ArchitectureCore.Steps count before out := by
  cases call with
  | run decoded valid firmware returned service compatible =>
    have entered : ArchitectureCore.Step _ _ := ⟨_,_,decoded,.interrupt _ _ _ _ valid⟩
    have leave := ArchitectureCore.iret_step returned
    have tail := bios_execution_architecture_append firmware
      (ArchitectureCore.Steps.succ leave (ArchitectureCore.Steps.zero _))
    simpa [Nat.add_assoc] using ArchitectureCore.Steps.succ entered tail

/-- Deterministic external queue/request update for an observed event.
A keyboard event must consume the actual next processed key. Teletype records
request bytes/page/color without interpreting physical display behavior. -/
def observeBiosEvent (world : BiosWorld) : BiosEvent → Option BiosWorld
  | .keyboard key => match world.keys with
    | [] => none
    | first::remaining => if first=key then some {world with keys := remaining} else none
  | .teletype request => some {world with teletype := world.teletype++[request]}

def observeBiosEvents : BiosWorld → List BiosEvent → Option BiosWorld
  | world,[] => some world
  | world,event::events => (observeBiosEvent world event).bind
      (fun next => observeBiosEvents next events)

theorem bios_service_observed {entered exited : State} {world after : BiosWorld} {event : BiosEvent}
    (service : BiosService entered exited world after event) : observeBiosEvent world event=some after := by
  cases service with
  | keyboard key remaining available function result =>
    simp [observeBiosEvent,available]
  | teletype function => rfl

theorem bios_machine_call_observed {count : Nat} {before out : State} {world after : BiosWorld}
    {event : BiosEvent} (call : BiosMachineCall count before out world after event) :
    observeBiosEvent world event=some after := by
  cases call with
  | run decoded valid firmware returned service compatible => exact bios_service_observed service

/-- Interpreter CPU instructions preserve the external world. An observable
BIOS call consumes its actual INT/firmware/IRET path as one annotated chunk.
The relation enforces event order and does not collapse firmware into an
assumed Lisp result. Every call still needs its concrete execution witness. -/
inductive BiosExecution : Nat → State → State → BiosWorld → BiosWorld → List BiosEvent → Prop where
  | zero (st : State) (world : BiosWorld) : BiosExecution 0 st st world world []
  | cpu {n : Nat} {st middle out : State} {world after : BiosWorld} {events : List BiosEvent} :
      RuntimeCore.Step st middle → BiosExecution n middle out world after events →
      BiosExecution (n+1) st out world after events
  | service {n count : Nat} {st middle out : State} {world next after : BiosWorld}
      {event : BiosEvent} {events : List BiosEvent} :
      BiosMachineCall count st middle world next event →
      BiosExecution n middle out next after events →
      BiosExecution (count+n) st out world after (event::events)

theorem bios_execution_steps {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : BiosExecution count st out world after events) :
    ArchitectureCore.Steps count st out := by
  induction run with
  | zero st world => exact .zero st
  | cpu step tail ih => exact .succ (ArchitectureCore.base_step_lift step) ih
  | service call tail ih => exact bios_execution_architecture_append (bios_machine_call_steps call) ih

theorem bios_execution_observed {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (run : BiosExecution count st out world after events) :
    observeBiosEvents world events=some after := by
  induction run with
  | zero st world => rfl
  | cpu step tail ih => exact ih
  | service call tail ih =>
    simpa only [observeBiosEvents,bios_machine_call_observed call,Option.bind] using ih

theorem bios_execution_append {n m : Nat} {st middle out : State} {world next after : BiosWorld}
    {firstEvents secondEvents : List BiosEvent}
    (first : BiosExecution n st middle world next firstEvents)
    (second : BiosExecution m middle out next after secondEvents) :
    BiosExecution (n+m) st out world after (firstEvents++secondEvents) := by
  induction first with
  | zero st world => simpa only [Nat.zero_add,List.nil_append] using second
  | cpu step tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using BiosExecution.cpu step (ih second)
  | service call tail ih =>
    simpa only [Nat.add_assoc,List.cons_append] using BiosExecution.service call (ih second)

theorem bios_execution_base_steps {count : Nat} {st out : State}
    (run : RuntimeCore.Steps count st out) (world : BiosWorld) :
    BiosExecution count st out world world [] := by
  induction run with
  | zero st => exact .zero st world
  | succ step tail ih => exact .cpu step ih

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_machine_call_steps
#print axioms SectorLisp.X86.bios_service_observed
#print axioms SectorLisp.X86.bios_machine_call_observed
#print axioms SectorLisp.X86.bios_execution_steps
#print axioms SectorLisp.X86.bios_execution_observed
#print axioms SectorLisp.X86.bios_execution_append
#print axioms SectorLisp.X86.bios_execution_base_steps
