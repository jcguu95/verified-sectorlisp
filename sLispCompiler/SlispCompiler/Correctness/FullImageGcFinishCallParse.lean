import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcFinishCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xffac)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageGcFinishCallConsumed (machine : Machine) : Machine := fullImageFreshTwoConsumed machine 322

def fullImageGcFinishCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageQueuedTripleEvents machine 322 0xe8

/-- CALL321 consumes the preceding POP's actual retained E8, then reads
AC/FF from the aligned raw322 RAM word. -/
def fullCompile_gc_finish_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0xe8]) (next : machine.prefetch.nextOffset = 322)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcFinishCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_gcFinish_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 322) = 0xac := by
    simpa [show SectorLisp.X86.binaryByte 322 = 172 by rfl] using window 2 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 323) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 323 = 255 by rfl] using window 3 (by decide)
  have word : fullImageFreshTripleWord machine 322 = 0xffac := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 322+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 323 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 322)).aligned = true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  have read := fullImage_queued_triple_read machine 322 0xe8 queued next owner aligned
  rw [word] at read
  exact {
    events := fullImageGcFinishCallEvents machine
    bytes := [0xe8,0xac,0xff]
    decoded := fullImageGcFinishCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
