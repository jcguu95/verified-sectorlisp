import SlispCompiler.Correctness.FullImageGcFreshPairParse
import SlispCompiler.Correctness.FullImageEvconPreludeCode
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvconCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0x000c)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageEvconCallConsumed (machine : Machine) : Machine :=
  fullImageFreshTripleConsumed machine 394

def fullImageEvconCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageFreshTripleEvents machine 394

/-- The third-byte refill retains the actual raw397 high byte, whose value
is unrestricted; only E8/0C/00 belongs to this decoded CALL. -/
def fullCompile_evcon_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 394)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvconCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evconPrelude_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 394) = 0xe8 := by
    simpa [show SectorLisp.X86.binaryByte 394 = 232 by rfl] using window 4 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 395) = 0x0c := by
    simpa [show SectorLisp.X86.binaryByte 395 = 12 by rfl] using window 5 (by decide)
  have third : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 396) = 0x00 := by
    simpa [show SectorLisp.X86.binaryByte 396 = 0 by rfl] using window 6 (by decide)
  have word : fullImageFreshTripleWord machine 394 = 0x0ce8 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 394+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 395 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have lowThird : BusAccess.lowByte (fullImageFreshTripleWord machine 396) = 0x00 := by
    exact (fullImageRam_read16_lowByte _ _).trans (by rw [cs]; exact third)
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 394)).aligned = true := by rw [fixed]; decide
  have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) ((394 : Word)+2))).aligned = true := by rw [fixed]; decide
  have read := fullImage_fresh_triple_read machine 394 fresh next owner aligned0 aligned1
  change PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
    (fullImageEvconCallEvents machine)
    [BusAccess.lowByte (fullImageFreshTripleWord machine 394),
     BusAccess.highByte (fullImageFreshTripleWord machine 394),
     BusAccess.lowByte (fullImageFreshTripleWord machine 396)]
    (fullImageEvconCallConsumed machine) machine.arch.memory at read
  rw [word,lowThird] at read
  exact {
    events := fullImageEvconCallEvents machine
    bytes := [0xe8,0x0c,0x00]
    decoded := fullImageEvconCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
