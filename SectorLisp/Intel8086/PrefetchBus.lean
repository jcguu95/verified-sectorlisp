import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.PrefetchQueue

namespace SectorLisp.Intel8086
namespace PrefetchBus

/-- Intel1979 printed2-3..5,2-15 and4-37. These are completed BIU
transactions and EU byte-consumption events. The global controller must
schedule them with requests, HOLD/LOCK, reset and bus-cycle timing; this
relation does not claim a complete clock or arbitration model. -/
def target (machine : Machine) : BusAccess.Target :=
  .memory (SectorLisp.X86.physical (machine.arch.segments .cs)
    machine.prefetch.nextOffset)

/-- Code bytes come from the actual device response, not the RAM snapshot.
A read may update the world; refresh RAM without changing already queued
bytes, registers, segments, IP or flags. -/
def appendWord {World : Type} (platform : OperandBus.Platform World)
    (machine : Machine) (world : World) (value : Word) : Machine :=
  { machine with
    arch := OperandBus.refresh platform machine.arch world
    prefetch :=
      { bytes := machine.prefetch.bytes ++
          [BusAccess.lowByte value, BusAccess.highByte value]
        nextOffset := machine.prefetch.nextOffset + 2 }
    queueOperation := .none }

def appendOddByte {World : Type} (platform : OperandBus.Platform World)
    (machine : Machine) (world : World) (value : Byte) : Machine :=
  { machine with
    arch := OperandBus.refresh platform machine.arch world
    prefetch :=
      { bytes := machine.prefetch.bytes ++ [value]
        nextOffset := machine.prefetch.nextOffset + 1 }
    queueOperation := .none }

inductive Fetch {World : Type} (platform : OperandBus.Platform World) :
    Machine → World → List BusAccess.Beat → Machine → World → Prop where
  | word (before : Machine) (world afterWorld : World) (value : Word)
      (owner : before.busOwner = .cpu)
      (aligned : (target before).aligned = true)
      (capacity : before.prefetch.bytes.length ≤ 4)
      (response : platform.bus.step world
        (.readAlignedWord (target before) value) afterWorld) :
      Fetch platform before world [.readAlignedWord (target before) value]
        (appendWord platform before afterWorld value) afterWorld
  | initialOdd (before : Machine) (world afterWorld : World) (value : Byte)
      (owner : before.busOwner = .cpu)
      (odd : (target before).aligned = false)
      (empty : before.prefetch.bytes = [])
      (response : platform.bus.step world (.readByte (target before) value) afterWorld) :
      Fetch platform before world [.readByte (target before) value]
        (appendOddByte platform before afterWorld value) afterWorld

inductive Event where
  | bus (beat : BusAccess.Beat)
  | consumed (first : Bool) (value : Byte)

def consumeOperation (first : Bool) : QueueOperation :=
  if first then .firstByte else .subsequentByte

/-- A decoder input stream can span several refills. Six bytes is queue
capacity, not an instruction-length limit. Every consumed byte is the actual
queue head. Fetches chain the actual world; consumption does not reread RAM.
No branch/reinitialization is permitted inside this one-instruction stream.
Previously prefetched initial contents require provenance from prior fetches;
the decoder bridge must retain that history rather than assume current RAM. -/
inductive ReadBytes {World : Type} (platform : OperandBus.Platform World) :
    Bool → Machine → World → List Event → List Byte → Machine → World → Prop where
  | done (first : Bool) (machine : Machine) (world : World) :
      ReadBytes platform first machine world [] [] machine world
  | fetch (first : Bool) (before middle after : Machine)
      (world middleWorld afterWorld : World) (beats : List BusAccess.Beat)
      (events : List Event) (bytes : List Byte)
      (response : Fetch platform before world beats middle middleWorld)
      (rest : ReadBytes platform first middle middleWorld events bytes after afterWorld) :
      ReadBytes platform first before world
        (beats.map Event.bus ++ events) bytes after afterWorld
  | consume (first : Bool) (before after : Machine) (world afterWorld : World)
      (value : Byte) (queueTail bytes : List Byte) (events : List Event)
      (head : before.prefetch.bytes = value :: queueTail)
      (rest : ReadBytes platform false
        (Prefetch.consume before queueTail (consumeOperation first)) world
        events bytes after afterWorld) :
      ReadBytes platform first before world
        (.consumed first value :: events) (value :: bytes) after afterWorld

theorem word_capacity {World : Type} (platform : OperandBus.Platform World)
    (machine : Machine) (world : World) (value : Word)
    (capacity : machine.prefetch.bytes.length ≤ 4) :
    (appendWord platform machine world value).prefetch.WellFormed := by
  simp only [appendWord, PrefetchQueue.WellFormed, List.length_append,
    List.length_cons, List.length_nil]
  omega

theorem odd_capacity {World : Type} (platform : OperandBus.Platform World)
    (machine : Machine) (world : World) (value : Byte)
    (empty : machine.prefetch.bytes = []) :
    (appendOddByte platform machine world value).prefetch.WellFormed := by
  simp [appendOddByte, PrefetchQueue.WellFormed, empty]

theorem fetch_preserves_capacity {World : Type} {platform : OperandBus.Platform World}
    {before after : Machine} {world afterWorld : World} {beats : List BusAccess.Beat}
    (fetch : Fetch platform before world beats after afterWorld) :
    after.prefetch.WellFormed := by
  cases fetch <;>
    simp_all [appendWord, appendOddByte, PrefetchQueue.WellFormed] <;> omega

theorem fetch_control_frame {World : Type} {platform : OperandBus.Platform World}
    {before after : Machine} {world afterWorld : World} {beats : List BusAccess.Beat}
    (fetch : Fetch platform before world beats after afterWorld) :
    after.arch.regs = before.arch.regs ∧
    after.arch.segments = before.arch.segments ∧
    after.arch.ip = before.arch.ip ∧ after.arch.flags = before.arch.flags := by
  cases fetch <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem fetch_ram_projection {World : Type} {platform : OperandBus.Platform World}
    {before after : Machine} {world afterWorld : World} {beats : List BusAccess.Beat}
    (fetch : Fetch platform before world beats after afterWorld) :
    after.arch.memory = platform.ram afterWorld := by
  cases fetch <;> rfl

end PrefetchBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.PrefetchBus.word_capacity
#print axioms SectorLisp.Intel8086.PrefetchBus.odd_capacity
#print axioms SectorLisp.Intel8086.PrefetchBus.fetch_preserves_capacity
#print axioms SectorLisp.Intel8086.PrefetchBus.fetch_control_frame
#print axioms SectorLisp.Intel8086.PrefetchBus.fetch_ram_projection
