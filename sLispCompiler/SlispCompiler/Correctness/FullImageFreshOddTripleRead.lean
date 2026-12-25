import SlispCompiler.Correctness.FullImageFreshOddPairRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshOddTripleConsumed (machine : Machine) (cursor : Word) : Machine :=
  Prefetch.consume (fullImageFreshOddPairConsumed machine cursor) [] .subsequentByte

def fullImageFreshOddTripleEvents (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  fullImageFreshOddPairEvents machine cursor ++
    [.consumed false (BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1)))]

/-- A fresh odd three-byte read consumes the real retained high byte from the
same pair-read history. No expected RAM response is assumed. -/
theorem fullImage_fresh_odd_triple_read (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (odd : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = false)
    (aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+1))).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshOddTripleEvents machine cursor)
      [fullImageFreshOddPairByte machine cursor,BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1)),
        BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1))]
      (fullImageFreshOddTripleConsumed machine cursor) machine.arch.memory := by
  have pair := fullImage_fresh_odd_pair_read machine cursor fresh next owner odd aligned
  have rest : PrefetchBus.ReadBytes OperandBus.ramPlatform false (fullImageFreshOddPairConsumed machine cursor)
      machine.arch.memory [.consumed false (BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1)))]
      [BusAccess.highByte (fullImageFreshTripleWord machine (cursor+1))]
      (fullImageFreshOddTripleConsumed machine cursor) machine.arch.memory :=
    PrefetchBus.ReadBytes.consume false _ _ _ _ _ [] [] [] rfl (PrefetchBus.ReadBytes.done false _ _)
  exact fullImage_read_append pair rest

end SlispCompiler.Correctness
