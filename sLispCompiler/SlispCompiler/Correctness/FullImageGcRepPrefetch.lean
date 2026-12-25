import SlispCompiler.Correctness.FullImageGcCallRoot
import SectorLisp.Intel8086.RunControl

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Exactly the two consumed bytes, independently checked by the general
8086 decoder. The next MOV's opcode is not part of this input. -/
def fullImageGcRepDecoded : Decoded :=
  { rawPrefixes := [.repeat .f3]
    prefixAssessment := assessPrefixes [.repeat .f3]
    instruction := .string .movs .byte
    formValid := by decide
    length := 2
    remaining := [] }

theorem fullImageGcRep_intel_decode :
    SectorLisp.Intel8086.decode [0xf3,0xa4] = .ok fullImageGcRepDecoded := by
  rfl

/-- At odd raw463 the initial byte beat is followed by the aligned raw464
word beat. Consumption leaves the actual raw465 MOV opcode in the queue. -/
def fullImageGcRepConsumed (machine : Machine) : Machine :=
  { machine with
    prefetch := { bytes := [0x89], nextOffset := 466 }
    queueOperation := .subsequentByte }

def fullImageGcRepFetchEvents : List PrefetchBus.Event :=
  [.bus (.readByte (.memory (physical 0x2000 463)) 0xf3),
   .consumed true 0xf3,
   .bus (.readAlignedWord (.memory (physical 0x2000 464)) 0x89a4),
   .consumed false 0xa4]

/-- A fresh queue and a RAM platform construct the actual prefetch history
from the emitted runtime. No successful parse or fetch history is assumed.
This is the compositional BIU relation; per-beat clock scheduling is separate. -/
def fullCompile_gc_rep_prefetch {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : machine.arch.ip = 463)
    (fresh : machine.prefetch.bytes = [])
    (cursor : machine.prefetch.nextOffset = machine.arch.ip)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcRepConsumed machine) machine.arch.memory machine.arch.memory := by
  have segment := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  have actualCs : machine.arch.segments .cs = 0x2000 := by rw [cs,segment]; rfl
  have next : machine.prefetch.nextOffset = 463 := cursor.trans entry
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 463) (by decide) (by decide)
  have byte0 : machine.arch.memory (physical 0x2000 463) = 0xf3 := by
    simpa [segment,show binaryByte 463 = 243 by rfl] using loaded 0 (by decide)
  have byte1 : machine.arch.memory (physical 0x2000 464) = 0xa4 := by
    simpa [segment,show binaryByte 464 = 164 by rfl] using loaded 1 (by decide)
  have byte2 : machine.arch.memory (physical 0x2000 465) = 0x89 := by
    simpa [segment,show binaryByte 465 = 137 by rfl] using loaded 2 (by decide)
  let first := PrefetchBus.appendOddByte OperandBus.ramPlatform machine
    machine.arch.memory 0xf3
  let firstConsumed := Prefetch.consume first [] .firstByte
  let word := PrefetchBus.appendWord OperandBus.ramPlatform firstConsumed
    machine.arch.memory 0x89a4
  have oddFetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readByte (.memory (physical 0x2000 463)) 0xf3] first machine.arch.memory := by
    have response := BusAccess.RamStep.readByte machine.arch.memory (physical 0x2000 463)
    rw [byte0] at response
    simpa only [PrefetchBus.target,actualCs,next] using
      (PrefetchBus.Fetch.initialOdd (platform := OperandBus.ramPlatform) machine machine.arch.memory machine.arch.memory
      0xf3 owner (by simp [PrefetchBus.target,actualCs,next,BusAccess.Target.aligned,physical])
      fresh (by simpa only [PrefetchBus.target,actualCs,next,
        OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have wordFetch : PrefetchBus.Fetch OperandBus.ramPlatform firstConsumed machine.arch.memory
      [.readAlignedWord (.memory (physical 0x2000 464)) 0x89a4] word machine.arch.memory := by
    have actualWord : read16 machine.arch.memory (physical 0x2000 464) = 0x89a4 := by
      unfold read16
      rw [show physical 0x2000 464 + 1 = physical 0x2000 465 by decide,byte1,byte2]
      rfl
    have response := BusAccess.RamStep.readWord machine.arch.memory (physical 0x2000 464)
    rw [actualWord] at response
    simpa [word,PrefetchBus.target,firstConsumed,first,Prefetch.consume,
      PrefetchBus.appendOddByte,OperandBus.refresh,OperandBus.ramPlatform,actualCs,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) firstConsumed machine.arch.memory machine.arch.memory
      0x89a4 owner
      (by simp [PrefetchBus.target,firstConsumed,first,Prefetch.consume,
        PrefetchBus.appendOddByte,OperandBus.refresh,OperandBus.ramPlatform,actualCs,next,BusAccess.Target.aligned,physical])
      (by simp [firstConsumed,Prefetch.consume])
      (by simpa [PrefetchBus.target,firstConsumed,first,Prefetch.consume,
        PrefetchBus.appendOddByte,OperandBus.refresh,OperandBus.ramPlatform,
        BusAccess.ramInterface,actualCs,next] using response))
  refine {
    events := fullImageGcRepFetchEvents
    bytes := [0xf3,0xa4]
    decoded := fullImageGcRepDecoded
    actualParse := fullImageGcRep_intel_decode
    exhausted := rfl
    read := ?_ }
  have consumedEq : Prefetch.consume word [0x89] .subsequentByte =
      fullImageGcRepConsumed machine := by
    simp [word,firstConsumed,first,Prefetch.consume,PrefetchBus.appendWord,
      PrefetchBus.appendOddByte,OperandBus.refresh,OperandBus.ramPlatform,
      fullImageGcRepConsumed,next]
  rw [← consumedEq]
  exact PrefetchBus.ReadBytes.fetch true _ _ _ _ _ _ _ _ _ oddFetch
    (PrefetchBus.ReadBytes.consume true _ _ _ _ 0xf3 [] _ _
      (by simp [first,PrefetchBus.appendOddByte,fresh])
      (PrefetchBus.ReadBytes.fetch false _ _ _ _ _ _ _ _ _ wordFetch
        (PrefetchBus.ReadBytes.consume false _ _ _ _ 0xa4 [0x89] _ _
          (by simp [word,firstConsumed,PrefetchBus.appendWord,Prefetch.consume,
            BusAccess.lowByte,BusAccess.highByte])
          (PrefetchBus.ReadBytes.done false _ _))))

end SlispCompiler.Correctness
