import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshOddPairByte (machine : Machine) (cursor : Word) : Byte :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)

def fullImageFreshOddPairConsumed (machine : Machine) (cursor : Word) : Machine :=
  fullImageGcPairConsumed machine (cursor+1) (fullImageFreshTripleWord machine (cursor+1))

def fullImageFreshOddPairEvents (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  [.bus (.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))
    (fullImageFreshOddPairByte machine cursor))] ++
    fullImageGcPairEvents machine (cursor+1) (fullImageFreshOddPairByte machine cursor)
      (fullImageFreshTripleWord machine (cursor+1))

/-- Fresh odd entry takes one actual RAM byte and one aligned word, retaining
the third byte for the following instruction. -/
theorem fullImage_fresh_odd_pair_read (machine : Machine) (cursor : Word)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (odd : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = false)
    (aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (cursor+1))).aligned = true) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshOddPairEvents machine cursor)
      [fullImageFreshOddPairByte machine cursor,BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1))]
      (fullImageFreshOddPairConsumed machine cursor) machine.arch.memory := by
  let value := fullImageFreshOddPairByte machine cursor
  let fetched := PrefetchBus.appendOddByte OperandBus.ramPlatform machine machine.arch.memory value
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) value]
      fetched machine.arch.memory := by
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.initialOdd (platform := OperandBus.ramPlatform) machine machine.arch.memory machine.arch.memory value owner
        (by simpa only [PrefetchBus.target,next] using odd) fresh
        (by simpa only [value,fullImageFreshOddPairByte,PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface]
          using (BusAccess.RamStep.readByte machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor))))
  have queue : fetched.prefetch.bytes = [value] := by simp [fetched,PrefetchBus.appendOddByte,fresh]
  have cursorNext : fetched.prefetch.nextOffset = cursor+1 := by simp [fetched,PrefetchBus.appendOddByte,next]
  have read := fullImageGc_queued_pair (machine := fetched) (word := fullImageFreshTripleWord machine (cursor+1))
    queue cursorNext owner aligned rfl
  exact PrefetchBus.ReadBytes.fetch true machine fetched _ _ _ _ _ _ _ fetch read

end SlispCompiler.Correctness
