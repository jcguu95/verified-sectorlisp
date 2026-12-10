import SectorLisp.X86.ByteAlu

namespace SectorLisp.Intel8086

abbrev Word := SectorLisp.X86.Word
abbrev Byte := SectorLisp.X86.Byte
abbrev Address := SectorLisp.X86.Address
abbrev Memory := SectorLisp.X86.Memory
abbrev Reg := SectorLisp.X86.Reg
abbrev ByteReg := SectorLisp.X86.ByteReg
abbrev Segment := SectorLisp.X86.Segment
abbrev Flags := SectorLisp.X86.Flags
abbrev ArchitecturalState := SectorLisp.X86.State
abbrev PortAddress := BitVec 16

/-- Execution modes are architectural control states, not host emulator UI. -/
inductive ExecutionMode where
  | running | halted | waiting | resetHeld
  deriving DecidableEq, Repr

inductive Configuration where
  | minimum | maximum
  deriving DecidableEq, Repr

/-- The 8086 has a six-byte instruction queue. Queue contents are separate
from RAM: a memory write does not automatically rewrite prefetched bytes. -/
structure PrefetchQueue where
  bytes : List Byte
  nextOffset : Word

def PrefetchQueue.WellFormed (queue : PrefetchQueue) : Prop :=
  queue.bytes.length ≤ 6

inductive QueueOperation where
  | none | firstByte | reinitialized | subsequentByte
  deriving DecidableEq, Repr

/-- Pending CPU-generated and latched requests. INTR is level-triggered
and intentionally is NOT represented by a latched request in this record. -/
structure PendingInterrupts where
  internal : Option Byte
  nmi : Bool
  singleStep : Bool

/-- Recognition deferral is distinct from IF. The instruction semantics must
set and retire these delays according to the manual's MOV/POP-segment,
STI, IRET, and prefix rules. Merely defining this record does not certify them. -/
structure InterruptWindow where
  externalDeferred : Bool
  maskableDeferred : Bool
  singleStepDeferred : Bool

/-- External inputs are supplied by the environment, not by Lisp results. -/
structure Inputs where
  reset : Bool
  intr : Bool
  nmi : Bool
  testReady : Bool
  hold : Bool
  request0 : Bool
  request1 : Bool

inductive BusOwner where
  | cpu | dma | requester0 | requester1
  deriving DecidableEq, Repr

structure Machine where
  arch : ArchitecturalState
  mode : ExecutionMode
  configuration : Configuration
  prefetch : PrefetchQueue
  queueOperation : QueueOperation
  pending : PendingInterrupts
  recognition : InterruptWindow
  previousNmiLevel : Bool
  busOwner : BusOwner
  locked : Bool

/-- Reset fixes the documented flags; reserved FLAGS-image bits remain
outside the nine-flag architectural record. Intel1979 printed page 2-29. -/
def clearedFlags : Flags :=
  ⟨false, false, false, false, false, false, false, false, false⟩

/-- The manual does not specify the general registers after RESET. They are
an explicit arbitrary input, rather than silently zeroed or preserved. RESET
does not itself initialize external memory. Intel1979 table 2-4, page 2-29. -/
def resetArchitectural (memory : Memory) (registers : Reg → Word) : ArchitecturalState :=
  { regs := registers
    segments := fun segment => if segment = .cs then BitVec.ofNat 16 0xffff else 0
    ip := 0
    flags := clearedFlags
    memory := memory }

def ResetArchitectural (before after : ArchitecturalState) : Prop :=
  ∃ registers, after = resetArchitectural before.memory registers

/-- CPU post-RESET facts listed by table 2-4. Control fields not fixed by that
table are deliberately not given invented reset values by this relation. -/
def ResetCompletion (before after : Machine) : Prop :=
  ResetArchitectural before.arch after.arch ∧
  after.mode = .running ∧ after.prefetch.bytes = []

theorem reset_control (memory : Memory) (registers : Reg → Word) :
    (resetArchitectural memory registers).ip = 0 ∧
    (resetArchitectural memory registers).segments .cs = BitVec.ofNat 16 0xffff ∧
    (resetArchitectural memory registers).segments .ds = 0 ∧
    (resetArchitectural memory registers).segments .ss = 0 ∧
    (resetArchitectural memory registers).segments .es = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem reset_entry_address (memory : Memory) (registers : Reg → Word) :
    SectorLisp.X86.physical ((resetArchitectural memory registers).segments .cs)
      (resetArchitectural memory registers).ip = BitVec.ofNat 20 0xffff0 := by
  rfl

theorem reset_postcondition {before after : ArchitecturalState}
    (reset : ResetArchitectural before after) :
    after.ip = 0 ∧ after.segments .cs = BitVec.ofNat 16 0xffff ∧
    after.flags = clearedFlags ∧ after.memory = before.memory := by
  obtain ⟨registers, rfl⟩ := reset
  exact ⟨rfl, rfl, rfl, rfl⟩

end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.reset_control
#print axioms SectorLisp.Intel8086.reset_entry_address
#print axioms SectorLisp.Intel8086.reset_postcondition
