import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImagePairlisPrep3Events
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisFirstConsCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xff8a)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImagePairlisFirstConsCallConsumed (machine : Machine) : Machine := fullImageFreshTwoConsumed machine 356

def fullImagePairlisFirstConsCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageQueuedTripleEvents machine 356 0xe8

/-- CALL355 consumes the actual retained E8 from MOV353, then reads
8A/FF from the aligned raw356 RAM word. -/
def fullCompile_pairlis_first_cons_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0xe8]) (next : machine.prefetch.nextOffset = 356)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImagePairlisFirstConsCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_pairlis_originalWindow compiled runtime (offset := 355) (length := 3) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 356) = 0x8a := by
    simpa [show SectorLisp.X86.binaryByte 356 = 138 by rfl] using window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 357) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 357 = 255 by rfl] using window 2 (by decide)
  have word : fullImageFreshTripleWord machine 356 = 0xff8a := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 356+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 357 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 356)).aligned = true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  have read := fullImage_queued_triple_read machine 356 0xe8 queued next owner aligned
  rw [word] at read
  exact {
    events := fullImagePairlisFirstConsCallEvents machine
    bytes := [0xe8,0x8a,0xff]
    decoded := fullImagePairlisFirstConsCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
