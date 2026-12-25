import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageEvlisDispatch223
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvlisHeadCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0x00af)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageEvlisHeadCallConsumed (machine : Machine) : Machine := fullImageFreshTwoConsumed machine 232

def fullImageEvlisHeadCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageQueuedTripleEvents machine 232 0xe8

/-- CALL437 consumes the preceding MOV's actual retained E8, then reads
AF/00 from the aligned raw438 RAM word. -/
def fullCompile_evlis_head_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0xe8]) (next : machine.prefetch.nextOffset = 232)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvlisHeadCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evlisPrelude_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 232) = 0xaf := by
    simpa [show SectorLisp.X86.binaryByte 232 = 175 by rfl] using window 5 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 233) = 0x00 := by
    simpa [show SectorLisp.X86.binaryByte 233 = 0 by rfl] using window 6 (by decide)
  have word : fullImageFreshTripleWord machine 232 = 0x00af := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 232+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 233 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 232)).aligned = true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  have read := fullImage_queued_triple_read machine 232 0xe8 queued next owner aligned
  rw [word] at read
  exact {
    events := fullImageEvlisHeadCallEvents machine
    bytes := [0xe8,0xaf,0x00]
    decoded := fullImageEvlisHeadCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
