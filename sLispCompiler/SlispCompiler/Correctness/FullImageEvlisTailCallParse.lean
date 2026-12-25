import SlispCompiler.Correctness.FullImageGcFreshPairParse
import SlispCompiler.Correctness.FullImageEvlisTailCode
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvlisTailCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xfff0)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageEvlisTailCallConsumed (machine : Machine) : Machine :=
  fullImageFreshTripleConsumed machine 236

def fullImageEvlisTailCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageFreshTripleEvents machine 236

/-- The third-byte refill retains the actual raw435 high byte, whose value
is unrestricted; only E8/F0/FF belongs to this decoded CALL. -/
def fullCompile_evlis_tail_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 236)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvlisTailCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evlisTail_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 236) = 0xe8 := by
    simpa [show SectorLisp.X86.binaryByte 236 = 232 by rfl] using window 2 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 237) = 0xf0 := by
    simpa [show SectorLisp.X86.binaryByte 237 = 240 by rfl] using window 3 (by decide)
  have third : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 238) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 238 = 255 by rfl] using window 4 (by decide)
  have word : fullImageFreshTripleWord machine 236 = 0xf0e8 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 236+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 237 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have lowThird : BusAccess.lowByte (fullImageFreshTripleWord machine 238) = 0xff := by
    exact (fullImageRam_read16_lowByte _ _).trans (by rw [cs]; exact third)
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 236)).aligned = true := by rw [fixed]; decide
  have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) ((236 : Word)+2))).aligned = true := by rw [fixed]; decide
  have read := fullImage_fresh_triple_read machine 236 fresh next owner aligned0 aligned1
  change PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
    (fullImageEvlisTailCallEvents machine)
    [BusAccess.lowByte (fullImageFreshTripleWord machine 236),
     BusAccess.highByte (fullImageFreshTripleWord machine 236),
     BusAccess.lowByte (fullImageFreshTripleWord machine 238)]
    (fullImageEvlisTailCallConsumed machine) machine.arch.memory at read
  rw [word,lowThird] at read
  exact {
    events := fullImageEvlisTailCallEvents machine
    bytes := [0xe8,0xf0,0xff]
    decoded := fullImageEvlisTailCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
