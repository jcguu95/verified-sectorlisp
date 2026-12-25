import SlispCompiler.Correctness.FullImageGcFreshPairParse
import SlispCompiler.Correctness.FullImagePairlisCode
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisSecondConsCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xff85)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImagePairlisSecondConsCallConsumed (machine : Machine) : Machine :=
  fullImageFreshTripleConsumed machine 360

def fullImagePairlisSecondConsCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageFreshTripleEvents machine 360

/-- The third-byte refill retains the actual raw363 high byte, whose value
is unrestricted; only E8/85/FF belongs to this decoded CALL. -/
def fullCompile_pairlis_second_cons_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 360)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImagePairlisSecondConsCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_pairlis_originalWindow compiled runtime (offset := 360) (length := 3) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 360) = 0xe8 := by
    simpa [show SectorLisp.X86.binaryByte 360 = 232 by rfl] using window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 361) = 0x85 := by
    simpa [show SectorLisp.X86.binaryByte 361 = 133 by rfl] using window 1 (by decide)
  have third : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 362) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 362 = 255 by rfl] using window 2 (by decide)
  have word : fullImageFreshTripleWord machine 360 = 0x85e8 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 360+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 361 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have lowThird : BusAccess.lowByte (fullImageFreshTripleWord machine 362) = 0xff := by
    exact (fullImageRam_read16_lowByte _ _).trans (by rw [cs]; exact third)
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 360)).aligned = true := by rw [fixed]; decide
  have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) ((360 : Word)+2))).aligned = true := by rw [fixed]; decide
  have read := fullImage_fresh_triple_read machine 360 fresh next owner aligned0 aligned1
  change PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
    (fullImagePairlisSecondConsCallEvents machine)
    [BusAccess.lowByte (fullImageFreshTripleWord machine 360),
     BusAccess.highByte (fullImageFreshTripleWord machine 360),
     BusAccess.lowByte (fullImageFreshTripleWord machine 362)]
    (fullImagePairlisSecondConsCallConsumed machine) machine.arch.memory at read
  rw [word,lowThird] at read
  exact {
    events := fullImagePairlisSecondConsCallEvents machine
    bytes := [0xe8,0x85,0xff]
    decoded := fullImagePairlisSecondConsCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
