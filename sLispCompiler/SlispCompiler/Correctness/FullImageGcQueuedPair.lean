import SlispCompiler.Correctness.FullImageGcRepEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcPairConsumed (machine : Machine) (cursor : Word) (word : Word) : Machine :=
  { machine with
    prefetch := { bytes := [BusAccess.highByte word], nextOffset := cursor+2 }
    queueOperation := .subsequentByte }

def fullImageGcPairEvents (machine : Machine) (cursor : Word) (first : Byte) (word : Word) :
    List PrefetchBus.Event :=
  [.consumed true first,
   .bus (.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) word),
   .consumed false (BusAccess.lowByte word)]

/-- Consume the actual queued opcode, fetch one real aligned RAM word, and
consume only its low byte. The high byte remains queued with its provenance
in this exact read history; RAM is not substituted for a previously queued byte. -/
theorem fullImageGc_queued_pair {machine : Machine} {cursor word : Word} {first : Byte}
    (queued : machine.prefetch.bytes = [first]) (next : machine.prefetch.nextOffset = cursor)
    (owner : machine.busOwner = .cpu)
    (aligned : (BusAccess.Target.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned = true)
    (actualWord : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor) = word) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcPairEvents machine cursor first word) [first,BusAccess.lowByte word]
      (fullImageGcPairConsumed machine cursor word) machine.arch.memory := by
  let firstConsumed := Prefetch.consume machine [] .firstByte
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform firstConsumed machine.arch.memory word
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform firstConsumed machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)) word]
      fetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)
    rw [actualWord] at response
    simpa only [fetched,PrefetchBus.target,firstConsumed,Prefetch.consume,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) firstConsumed
        machine.arch.memory machine.arch.memory word owner
        (by simpa only [PrefetchBus.target,firstConsumed,Prefetch.consume,next] using aligned)
        (by simp [firstConsumed,Prefetch.consume])
        (by simpa only [PrefetchBus.target,firstConsumed,Prefetch.consume,next,
          OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have consumed : Prefetch.consume fetched [BusAccess.highByte word] .subsequentByte =
      fullImageGcPairConsumed machine cursor word := by
    simp [fetched,firstConsumed,Prefetch.consume,PrefetchBus.appendWord,OperandBus.refresh,
      OperandBus.ramPlatform,fullImageGcPairConsumed,next]
  rw [← consumed]
  exact PrefetchBus.ReadBytes.consume true machine _ machine.arch.memory _ first [] _ _ queued
    (PrefetchBus.ReadBytes.fetch false _ _ _ _ _ _ _ _ _ fetch
      (PrefetchBus.ReadBytes.consume false fetched _ _ _ (BusAccess.lowByte word)
        [BusAccess.highByte word] _ _ (by simp [fetched,firstConsumed,PrefetchBus.appendWord,Prefetch.consume])
        (PrefetchBus.ReadBytes.done false _ _)))

/-- The CMP AL,0 prefetch produces the retained F3 byte required by the next
REP. In this actual history the REP entry queue is provably nonempty. -/
theorem fullCompile_gc_cmp_rep_queue {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0x3c]) (next : machine.prefetch.nextOffset = 462)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcPairEvents machine 462 0x3c 0xf300) [0x3c,0x00]
      (fullImageGcPairConsumed machine 462 0xf300) machine.arch.memory ∧
    (fullImageGcPairConsumed machine 462 0xf300).prefetch.bytes = [0xf3] ∧
    (fullImageGcPairConsumed machine 462 0xf300).prefetch.nextOffset = 464 ∧
    (fullImageGcPairConsumed machine 462 0xf300).prefetch.bytes ≠ [] := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 461) (by decide) (by decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 462) = 0x00 := by
    simpa [show SectorLisp.X86.binaryByte 462 = 0 by rfl] using loaded 1 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 463) = 0xf3 := by
    simpa [show SectorLisp.X86.binaryByte 463 = 243 by rfl] using loaded 2 (by decide)
  have actualWord : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 462) = 0xf300 := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 462+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 463 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  have segment := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  exact ⟨fullImageGc_queued_pair queued next owner
    (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,segment]) actualWord,
    rfl,rfl,by change [0xf3] ≠ ([] : List Byte); decide⟩

/-- The queued F3 entry follows the preceding CMP's actual word-fetch
provenance. Its REP parse retains the real raw465 opcode89. -/
def fullCompile_gc_rep_queued_prefetch {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0xf3]) (next : machine.prefetch.nextOffset = 464)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcRepConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 463) (by decide) (by decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 464) = 0xa4 := by
    simpa [show SectorLisp.X86.binaryByte 464 = 164 by rfl] using loaded 1 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 465) = 0x89 := by
    simpa [show SectorLisp.X86.binaryByte 465 = 137 by rfl] using loaded 2 (by decide)
  have actualWord : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 464) = 0x89a4 := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 464+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 465 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  have segment := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  exact {
    events := fullImageGcPairEvents machine 464 0xf3 0x89a4
    bytes := [0xf3,0xa4]
    decoded := fullImageGcRepDecoded
    actualParse := fullImageGcRep_intel_decode
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,segment]) actualWord }

def fullImageGcCmpDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .alu .cmp .byte (.reg .al) (.immediate 0)
  formValid := by decide
  length := 2
  remaining := [] }

theorem fullImageGcCmp_intel_decode :
    SectorLisp.Intel8086.decode [0x3c,0x00] = .ok fullImageGcCmpDecoded := rfl

def fullCompile_gc_cmp_rep_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0x3c]) (next : machine.prefetch.nextOffset = 462)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 462 0xf300)
      machine.arch.memory machine.arch.memory := {
  events := fullImageGcPairEvents machine 462 0x3c 0xf300
  bytes := [0x3c,0x00]
  decoded := fullImageGcCmpDecoded
  actualParse := fullImageGcCmp_intel_decode
  exhausted := rfl
  read := (fullCompile_gc_cmp_rep_queue compiled runtime cs queued next owner).1 }

end SlispCompiler.Correctness
