import SectorLisp.Intel8086.State

namespace SectorLisp.Intel8086
namespace Prefetch

/-- Queue actions describe actual RAM bytes and EU consumption. Their bus
scheduling, abortion and wait-state timing are separate transition obligations.
Intel1979 printed2-3..5,2-15,4-37. -/
inductive Event where
  | fetchedWord
  | fetchedInitialOddByte
  | consumedFirst (value : Byte)
  | consumedSubsequent (value : Byte)
  | reinitialized

def appendWord (machine : Machine) : Machine :=
  let queue := machine.prefetch
  let address := SectorLisp.X86.physical (machine.arch.segments .cs) queue.nextOffset
  { machine with
    prefetch :=
      { bytes := queue.bytes ++ [machine.arch.memory address, machine.arch.memory (address + 1)]
        nextOffset := queue.nextOffset + 2 }
    queueOperation := .none }

def appendInitialOddByte (machine : Machine) : Machine :=
  let queue := machine.prefetch
  let address := SectorLisp.X86.physical (machine.arch.segments .cs) queue.nextOffset
  { machine with
    prefetch :=
      { bytes := queue.bytes ++ [machine.arch.memory address]
        nextOffset := queue.nextOffset + 1 }
    queueOperation := .none }

def consume (machine : Machine) (tail : List Byte) (operation : QueueOperation) : Machine :=
  { machine with
    prefetch := { machine.prefetch with bytes := tail }
    queueOperation := operation }

/-- Reinitialize to the current architectural CS:IP after a control transfer.
An ordinary RAM write is not a queue reinitialization. -/
def reinitialize (machine : Machine) : Machine :=
  { machine with
    prefetch := { bytes := [], nextOffset := machine.arch.ip }
    queueOperation := .reinitialized }

inductive Step : Machine → Event → Machine → Prop where
  | word (machine : Machine)
      (aligned : machine.prefetch.nextOffset.toNat % 2 = 0)
      (capacity : machine.prefetch.bytes.length ≤ 4) :
      Step machine .fetchedWord (appendWord machine)
  | initialOdd (machine : Machine)
      (odd : machine.prefetch.nextOffset.toNat % 2 = 1)
      (empty : machine.prefetch.bytes = []) :
      Step machine .fetchedInitialOddByte (appendInitialOddByte machine)
  | first (machine : Machine) (value : Byte) (tail : List Byte)
      (head : machine.prefetch.bytes = value :: tail) :
      Step machine (.consumedFirst value) (consume machine tail .firstByte)
  | subsequent (machine : Machine) (value : Byte) (tail : List Byte)
      (head : machine.prefetch.bytes = value :: tail) :
      Step machine (.consumedSubsequent value) (consume machine tail .subsequentByte)
  | reinitialized (machine : Machine) :
      Step machine .reinitialized (reinitialize machine)

theorem word_capacity (machine : Machine) (capacity : machine.prefetch.bytes.length ≤ 4) :
    (appendWord machine).prefetch.WellFormed := by
  simp only [appendWord, PrefetchQueue.WellFormed, List.length_append,
    List.length_cons, List.length_nil]
  omega

theorem initial_odd_capacity (machine : Machine) (empty : machine.prefetch.bytes = []) :
    (appendInitialOddByte machine).prefetch.WellFormed := by
  simp [appendInitialOddByte, PrefetchQueue.WellFormed, empty]

theorem consume_capacity (machine : Machine) (value : Byte) (tail : List Byte)
    (head : machine.prefetch.bytes = value :: tail)
    (wellFormed : machine.prefetch.WellFormed) (operation : QueueOperation) :
    (consume machine tail operation).prefetch.WellFormed := by
  unfold PrefetchQueue.WellFormed at wellFormed
  rw [head] at wellFormed
  simp only [List.length_cons] at wellFormed
  simp only [consume, PrefetchQueue.WellFormed]
  omega

theorem reinitialize_empty (machine : Machine) :
    (reinitialize machine).prefetch.bytes = [] ∧
    (reinitialize machine).prefetch.nextOffset = machine.arch.ip := ⟨rfl, rfl⟩

theorem step_preserves_arch {before after : Machine} {event : Event}
    (step : Step before event after) : after.arch = before.arch := by
  cases step <;> rfl

theorem step_preserves_capacity {before after : Machine} {event : Event}
    (step : Step before event after) (wellFormed : before.prefetch.WellFormed) :
    after.prefetch.WellFormed := by
  cases step with
  | word aligned capacity => exact word_capacity _ capacity
  | initialOdd odd empty => exact initial_odd_capacity _ empty
  | first value tail head => exact consume_capacity _ value tail head wellFormed _
  | subsequent value tail head => exact consume_capacity _ value tail head wellFormed _
  | reinitialized => simp [reinitialize, PrefetchQueue.WellFormed]

/-- Replacing RAM while retaining machine control state preserves all already
prefetched bytes. Self-modifying code therefore cannot bypass queue semantics. -/
theorem ram_write_keeps_queue (machine : Machine) (memory : Memory) :
    ({ machine with arch := { machine.arch with memory := memory } } : Machine).prefetch =
      machine.prefetch := rfl

end Prefetch
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.Prefetch.word_capacity
#print axioms SectorLisp.Intel8086.Prefetch.initial_odd_capacity
#print axioms SectorLisp.Intel8086.Prefetch.consume_capacity
#print axioms SectorLisp.Intel8086.Prefetch.reinitialize_empty
#print axioms SectorLisp.Intel8086.Prefetch.step_preserves_arch
#print axioms SectorLisp.Intel8086.Prefetch.step_preserves_capacity
#print axioms SectorLisp.Intel8086.Prefetch.ram_write_keeps_queue
