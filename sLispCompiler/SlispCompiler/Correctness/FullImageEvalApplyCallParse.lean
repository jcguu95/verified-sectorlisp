import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageEvalApplyPrefixCore
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xff96)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageEvalApplyCallConsumed (machine : Machine) : Machine := fullImageFreshTwoConsumed machine 438

def fullImageEvalApplyCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageQueuedTripleEvents machine 438 0xe8

/-- CALL437 consumes the preceding POP's actual retained E8, then reads
96/FF from the aligned raw438 RAM word. -/
def fullCompile_eval_apply_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0xe8]) (next : machine.prefetch.nextOffset = 438)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvalApplyCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evalApplyPrefix_originalWindow compiled runtime (offset := 435) (length := 5) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 438) = 0x96 := by
    simpa [show SectorLisp.X86.binaryByte 438 = 150 by rfl] using window 3 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 439) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 439 = 255 by rfl] using window 4 (by decide)
  have word : fullImageFreshTripleWord machine 438 = 0xff96 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 438+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 439 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 438)).aligned = true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  have read := fullImage_queued_triple_read machine 438 0xe8 queued next owner aligned
  rw [word] at read
  exact {
    events := fullImageEvalApplyCallEvents machine
    bytes := [0xe8,0x96,0xff]
    decoded := fullImageEvalApplyCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
