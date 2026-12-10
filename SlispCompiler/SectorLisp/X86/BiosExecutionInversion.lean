import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Every annotated firmware call contains the actual INT and IRET, even
when the firmware body has zero instructions. This gives a strict decrease
for inversion of finite architecture-counted executions. -/
theorem bios_machine_call_minimum {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (call : BiosMachineCall count before out world after event) : 2≤count := by
  cases call
  omega

/-- A zero architecture count cannot conceal a positive firmware chunk
or a CPU instruction; all state/world/event endpoints are unchanged. -/
theorem bios_execution_zero_count {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecution count before out world after events) (zeroCount : count=0) :
    before=out ∧ world=after ∧ events=[] := by
  cases run with
  | zero st world => exact ⟨rfl,rfl,rfl⟩
  | cpu first tail => omega
  | service call tail =>
    have minimum := bios_machine_call_minimum call
    omega

/-- Distinct endpoints force a positive execution count, without assuming
any particular instruction path or desired interpreter result. -/
theorem bios_execution_nonempty {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (different : before≠out) (run : BiosExecution count before out world after events) : count≠0 := by
  intro empty
  exact different (bios_execution_zero_count run empty).1

/-- The event kind of an extracted call must agree with the actual decoded
interrupt vector, even if the call carried its own decode certificate. -/
theorem bios_machine_call_vector {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent}
    {vector : Byte} (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
    (call : BiosMachineCall count before out world after event) : BiosVectorMatches vector event := by
  cases call with
  | run actualDecoded valid firmware returned service compatible =>
    have same := Option.some.inj (decoded.symm.trans actualDecoded)
    have vectorSame := ArchitectureCore.Instruction.interrupt.inj (congrArg Prod.fst same)
    rw [vectorSame]
    exact compatible

/-- An actual INT16 annotated call consumes a keyboard event; a video
observation cannot be substituted merely because both are BIOS services. -/
theorem bios_keyboard_call_event {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt (BitVec.ofNat 8 22),2))
    (call : BiosMachineCall count before out world after event) : ∃ key, event=.keyboard key := by
  have compatible := bios_machine_call_vector decoded call
  cases event with
  | keyboard key => exact ⟨key,rfl⟩
  | teletype request =>
    have different : BitVec.ofNat 8 22≠BitVec.ofNat 8 16 := by decide
    exact False.elim (different compatible)

/-- At a recognized interpreter opcode, a nonempty raw annotated execution
must start with the real CPU step. A BIOS chunk cannot reinterpret those
bytes as INT. The remaining run retains its exact world and event sequence. -/
theorem bios_execution_cpu_head {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    {instruction : RuntimeCore.Instruction} {length : Nat}
    (recognized : RuntimeCore.decode (fetch before)=some (instruction,length))
    (nonempty : count≠0) (run : BiosExecution count before out world after events) :
    ∃ tailCount middle, count=tailCount+1 ∧ RuntimeCore.Step before middle ∧
      BiosExecution tailCount middle out world after events := by
  cases run with
  | zero st world => exact False.elim (nonempty rfl)
  | cpu first tail => exact ⟨_,_,rfl,first,tail⟩
  | service call tail =>
    cases call with
    | run decoded valid firmware returned service compatible =>
      have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
      cases same

/-- At an actual INT opcode, a nonempty raw execution must start with a
finite BIOS chunk. RuntimeCore cannot silently supply an interpreter step
for INT. No desired BIOS output, ABI preservation or loop path is assumed. -/
theorem bios_execution_interrupt_head {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    {vector : Byte} (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
    (nonempty : count≠0) (run : BiosExecution count before out world after events) :
    ∃ callCount tailCount middle next event tailEvents,
      count=callCount+tailCount ∧ events=event::tailEvents ∧
      BiosMachineCall callCount before middle world next event ∧ 2≤callCount ∧
      BiosExecution tailCount middle out next after tailEvents := by
  cases run with
  | zero st world => exact False.elim (nonempty rfl)
  | cpu first tail =>
    obtain ⟨auxiliary,transition⟩ := first
    cases recognized : RuntimeCore.decode (fetch before) with
    | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at transition
    | some pair =>
      rcases pair with ⟨instruction,length⟩
      have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
      cases same
  | service call tail => exact ⟨_,_,_,_,_,_,rfl,rfl,call,bios_machine_call_minimum call,tail⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_machine_call_minimum
#print axioms SectorLisp.X86.bios_execution_zero_count
#print axioms SectorLisp.X86.bios_execution_nonempty
#print axioms SectorLisp.X86.bios_machine_call_vector
#print axioms SectorLisp.X86.bios_keyboard_call_event
#print axioms SectorLisp.X86.bios_execution_cpu_head
#print axioms SectorLisp.X86.bios_execution_interrupt_head
