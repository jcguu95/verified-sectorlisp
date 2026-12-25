import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCdrCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xfff0)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageGcCdrCallConsumed (machine : Machine) : Machine := fullImageFreshTwoConsumed machine 318

def fullImageGcCdrCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageQueuedTripleEvents machine 318 0xe8

/-- CALL317 consumes the preceding PUSH's actual retained E8, then reads
F0/FF from the aligned raw318 RAM word. -/
def fullCompile_gc_cdr_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0xe8]) (next : machine.prefetch.nextOffset = 318)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcCdrCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_gcCdr_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 318) = 0xf0 := by
    simpa [show SectorLisp.X86.binaryByte 318 = 240 by rfl] using window 3 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 319) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 319 = 255 by rfl] using window 4 (by decide)
  have word : fullImageFreshTripleWord machine 318 = 0xfff0 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 318+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 319 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 318)).aligned = true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  have read := fullImage_queued_triple_read machine 318 0xe8 queued next owner aligned
  rw [word] at read
  exact {
    events := fullImageGcCdrCallEvents machine
    bytes := [0xe8,0xf0,0xff]
    decoded := fullImageGcCdrCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
