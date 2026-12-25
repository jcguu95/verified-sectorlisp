import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xff69)
  formValid := by decide
  length := 3
  remaining := [] }

def fullImageGcCallConsumed (machine : Machine) : Machine :=
  { machine with prefetch := { bytes := [0x89], nextOffset := 456 }, queueOperation := .subsequentByte }

def fullImageGcCallEvents (machine : Machine) : List PrefetchBus.Event :=
  [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 452)) 0x69e8),
   .consumed true 0xe8,.consumed false 0x69,
   .bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 454)) 0x89ff),
   .consumed false 0xff]

/-- Both code words come from compiled RAM. In particular the speculative
raw455 opcode is consumed by neither the CALL nor its callee. -/
theorem fullCompile_gc_call_fresh_read {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 452)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcCallEvents machine) [0xe8,0x69,0xff]
      (fullImageGcCallConsumed machine) machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 452) (by decide) (by decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 452) = 0xe8 := by simpa [show SectorLisp.X86.binaryByte 452 = 232 by rfl] using loaded 0 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 453) = 0x69 := by simpa [show SectorLisp.X86.binaryByte 453 = 105 by rfl] using loaded 1 (by decide)
  have byte2 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 454) = 0xff := by simpa [show SectorLisp.X86.binaryByte 454 = 255 by rfl] using loaded 2 (by decide)
  have byte3 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 455) = 0x89 := by simpa [show SectorLisp.X86.binaryByte 455 = 137 by rfl] using loaded 3 (by decide)
  have word0 : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 452) = 0x69e8 := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 452+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 453 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  have word1 : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 454) = 0x89ff := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 454+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 455 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte2,byte3]
    rfl
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory 0x69e8
  let middle := Prefetch.consume (Prefetch.consume fetched [0x69] .firstByte) [] .subsequentByte
  let finalFetched := PrefetchBus.appendWord OperandBus.ramPlatform middle machine.arch.memory 0x89ff
  have fetch0 : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 452)) 0x69e8]
      fetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 452)
    rw [word0] at response
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory 0x69e8 owner
        (by simp [PrefetchBus.target,next,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment])
        (by simp [fresh])
        (by simpa only [PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have middleNext : middle.prefetch.nextOffset = 454 := by
    simp [middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next]
  have fetch1 : PrefetchBus.Fetch OperandBus.ramPlatform middle machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 454)) 0x89ff]
      finalFetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 454)
    rw [word1] at response
    simpa only [PrefetchBus.target,middleNext,
      show middle.arch.segments = machine.arch.segments by rfl] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) middle machine.arch.memory
        machine.arch.memory 0x89ff owner
        (by simp [PrefetchBus.target,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next,
          OperandBus.refresh,OperandBus.ramPlatform,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment])
        (by simp [middle,Prefetch.consume])
        (by simpa [PrefetchBus.target,middleNext,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,next,
          OperandBus.refresh,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have final : Prefetch.consume finalFetched [0x89] .subsequentByte = fullImageGcCallConsumed machine := by
    simp [finalFetched,middle,fetched,Prefetch.consume,PrefetchBus.appendWord,
      OperandBus.refresh,OperandBus.ramPlatform,fullImageGcCallConsumed,next]
  rw [← final]
  exact PrefetchBus.ReadBytes.fetch true machine fetched _ _ _ _ _ _ _ fetch0
    (PrefetchBus.ReadBytes.consume true fetched _ _ _ 0xe8 [0x69] _ _
      (by simp [fetched,PrefetchBus.appendWord,fresh,BusAccess.lowByte,BusAccess.highByte])
      (PrefetchBus.ReadBytes.consume false _ _ _ _ 0x69 [] _ _ rfl
        (PrefetchBus.ReadBytes.fetch false middle finalFetched _ _ _ _ _ _ _ fetch1
          (PrefetchBus.ReadBytes.consume false finalFetched _ _ _ 0xff [0x89] [] []
            (by simp [finalFetched,PrefetchBus.appendWord,middle,Prefetch.consume,
              BusAccess.lowByte,BusAccess.highByte])
            (PrefetchBus.ReadBytes.done false _ _)))))

def fullCompile_gc_call_fresh_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 452)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcCallConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageGcCallEvents machine
  bytes := [0xe8,0x69,0xff]
  decoded := fullImageGcCallDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullCompile_gc_call_fresh_read compiled runtime cs fresh next owner }

end SlispCompiler.Correctness
