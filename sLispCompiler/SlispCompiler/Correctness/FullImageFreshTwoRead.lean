import SlispCompiler.Correctness.FullImageFreshFourRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshTwoConsumed (machine : Machine) (cursor : Word) : Machine :=
  { machine with prefetch := {bytes := [],nextOffset := cursor+2},queueOperation := .subsequentByte }

def fullImageFreshTwoEvents (first : Bool) (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))
      (fullImageFreshTripleWord machine cursor)),
   .consumed first (BusAccess.lowByte (fullImageFreshTripleWord machine cursor)),
   .consumed false (BusAccess.highByte (fullImageFreshTripleWord machine cursor))]

/-- Consume both bytes of one actual aligned RAM refill. -/
theorem fullImage_fresh_two_read (first : Bool) (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform first machine machine.arch.memory
      (fullImageFreshTwoEvents first machine cursor)
      [BusAccess.lowByte (fullImageFreshTripleWord machine cursor),BusAccess.highByte (fullImageFreshTripleWord machine cursor)]
      (fullImageFreshTwoConsumed machine cursor) machine.arch.memory := by
  let value := fullImageFreshTripleWord machine cursor
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory value
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) value]
      fetched machine.arch.memory := by
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory value owner
        (by simpa only [PrefetchBus.target,next] using aligned) (by simp [fresh])
        (by simpa only [value,fullImageFreshTripleWord,PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface]
          using (BusAccess.RamStep.readWord machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))))
  have final : Prefetch.consume (Prefetch.consume fetched [BusAccess.highByte value]
      (PrefetchBus.consumeOperation first)) [] .subsequentByte = fullImageFreshTwoConsumed machine cursor := by
    simp [fetched,Prefetch.consume,PrefetchBus.appendWord,fullImageFreshTwoConsumed,OperandBus.refresh,OperandBus.ramPlatform,next]
  rw [← final]
  exact PrefetchBus.ReadBytes.fetch first _ _ _ _ _ _ _ _ _ fetch
    (PrefetchBus.ReadBytes.consume first _ _ _ _ _ [BusAccess.highByte value] _ _
      (by simp [fetched,PrefetchBus.appendWord,fresh,value])
      (PrefetchBus.ReadBytes.consume false _ _ _ _ _ [] [] [] rfl (PrefetchBus.ReadBytes.done false _ _)))

def fullImageQueuedTripleEvents (machine : Machine) (cursor : Word) (opcode : Byte) : List PrefetchBus.Event :=
  [.consumed true opcode] ++ fullImageFreshTwoEvents false machine cursor

/-- The opcode is consumed from its preceding queue history; both remaining
bytes come from the actual next RAM word. -/
theorem fullImage_queued_triple_read (machine : Machine) (cursor : Word) (opcode : Byte)
    (queued : machine.prefetch.bytes = [opcode]) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageQueuedTripleEvents machine cursor opcode)
      [opcode,BusAccess.lowByte (fullImageFreshTripleWord machine cursor),BusAccess.highByte (fullImageFreshTripleWord machine cursor)]
      (fullImageFreshTwoConsumed machine cursor) machine.arch.memory := by
  let middle := Prefetch.consume machine [] .firstByte
  have initial : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      [.consumed true opcode] [opcode] middle machine.arch.memory :=
    PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queued (PrefetchBus.ReadBytes.done false _ _)
  have rest := fullImage_fresh_two_read false middle cursor rfl next owner aligned
  exact fullImage_read_append initial rest

end SlispCompiler.Correctness
