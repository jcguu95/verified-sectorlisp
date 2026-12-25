import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageGcQueuedPair

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeTwoAligned (machine : Machine) (cursor : Word) : Bool :=
  (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned

def fullImageNativeTwoConsumed (queued : Bool) (machine : Machine) (cursor : Word) : Machine :=
  if queued || !fullImageNativeTwoAligned machine cursor then
    fullImageGcPairConsumed machine (cursor+1) (fullImageFreshTripleWord machine (cursor+1))
  else fullImageFreshTwoConsumed machine cursor

def fullImageNativeTwoEvents (queued : Bool) (machine : Machine) (cursor : Word) (opcode : Byte) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (cursor+1) opcode (fullImageFreshTripleWord machine (cursor+1))
  else if fullImageNativeTwoAligned machine cursor then fullImageFreshTwoEvents true machine cursor
  else [.bus (.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) opcode)] ++
    fullImageGcPairEvents machine (cursor+1) opcode (fullImageFreshTripleWord machine (cursor+1))

/-- The odd initial byte is fetched before the queued-pair read. Fresh even
and naturally queued odd entries share the same actual two-byte contract. -/
theorem fullImage_native_two_read (queued : Bool) (machine : Machine) (cursor : Word) (opcode second : Byte)
    (queue : machine.prefetch.bytes = if queued then [opcode] else [])
    (next : machine.prefetch.nextOffset = cursor+(if queued then 1 else 0))
    (owner : machine.busOwner = .cpu)
    (queuedOdd : queued = true → fullImageNativeTwoAligned machine cursor = false)
    (alignedNext : fullImageNativeTwoAligned machine cursor = false → fullImageNativeTwoAligned machine (cursor+1) = true)
    (actual : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor) = opcode)
    (high : BusAccess.highByte (fullImageFreshTripleWord machine cursor) = second)
    (low : BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1)) = second) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageNativeTwoEvents queued machine cursor opcode) [opcode,second]
      (fullImageNativeTwoConsumed queued machine cursor) machine.arch.memory := by
  cases queued with
  | true =>
      have odd := queuedOdd rfl
      have read := fullImageGc_queued_pair (machine := machine) (cursor := cursor+1)
        (word := fullImageFreshTripleWord machine (cursor+1)) (first := opcode) (by simpa using queue) (by simpa using next) owner (alignedNext odd) rfl
      simpa only [fullImageNativeTwoEvents,fullImageNativeTwoConsumed,low,Bool.true_or,ite_true] using read
  | false =>
      have fresh : machine.prefetch.bytes = [] := by simpa using queue
      have cursorEq : machine.prefetch.nextOffset = cursor := by simpa using next
      by_cases aligned : fullImageNativeTwoAligned machine cursor = true
      · have read := fullImage_fresh_two_read true machine cursor fresh cursorEq owner aligned
        have first : BusAccess.lowByte (fullImageFreshTripleWord machine cursor) = opcode :=
          (fullImageRam_read16_lowByte _ _).trans actual
        simpa [fullImageNativeTwoEvents,fullImageNativeTwoConsumed,aligned,first,high] using read
      · have odd : fullImageNativeTwoAligned machine cursor = false := Bool.eq_false_iff.mpr aligned
        let fetched := PrefetchBus.appendOddByte OperandBus.ramPlatform machine machine.arch.memory opcode
        have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
            [.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) opcode] fetched machine.arch.memory := by
          have response := BusAccess.RamStep.readByte machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)
          rw [actual] at response
          simpa only [PrefetchBus.target,cursorEq] using
            (PrefetchBus.Fetch.initialOdd machine machine.arch.memory machine.arch.memory opcode owner
              (by simpa only [PrefetchBus.target,cursorEq,fullImageNativeTwoAligned] using odd) fresh (by simpa only [PrefetchBus.target,cursorEq,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
        have rest := fullImageGc_queued_pair (machine := fetched) (cursor := cursor+1)
          (word := fullImageFreshTripleWord machine (cursor+1)) (first := opcode)
          (by simp [fetched,PrefetchBus.appendOddByte,fresh])
          (by simp [fetched,PrefetchBus.appendOddByte,cursorEq]) owner (alignedNext odd) rfl
        have read := PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory machine.arch.memory
          _ _ _ fetch rest
        have normalized : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
            (fullImageNativeTwoEvents false machine cursor opcode)
            [opcode,BusAccess.lowByte (fullImageFreshTripleWord machine (cursor+1))]
            (fullImageNativeTwoConsumed false machine cursor) machine.arch.memory := by
          simpa [fullImageNativeTwoEvents,fullImageNativeTwoConsumed,odd,fetched,
            PrefetchBus.appendOddByte,OperandBus.refresh,OperandBus.ramPlatform,fullImageGcPairEvents,fullImageGcPairConsumed] using read
        simpa only [low] using normalized

end SlispCompiler.Correctness
