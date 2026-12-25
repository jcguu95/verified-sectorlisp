import SlispCompiler.Correctness.FullImageGcFreshPairParse
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcFreshCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xfff5)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageGcFreshCallConsumed (machine : Machine) : Machine :=
  fullImageFreshTripleConsumed machine 312

def fullImageGcFreshCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageFreshTripleEvents machine 312

/-- The third-byte refill retains the actual raw315 high byte, whose value
is unrestricted; only E8/F5/FF belongs to this decoded CALL. -/
def fullCompile_gc_fresh_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 312)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcFreshCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_gcFresh_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 312) = 0xe8 := by
    simpa [show SectorLisp.X86.binaryByte 312 = 232 by rfl] using window 4 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 313) = 0xf5 := by
    simpa [show SectorLisp.X86.binaryByte 313 = 245 by rfl] using window 5 (by decide)
  have third : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 314) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 314 = 255 by rfl] using window 6 (by decide)
  have word : fullImageFreshTripleWord machine 312 = 0xf5e8 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 312+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 313 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have lowThird : BusAccess.lowByte (fullImageFreshTripleWord machine 314) = 0xff := by
    exact (fullImageRam_read16_lowByte _ _).trans (by rw [cs]; exact third)
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 312)).aligned = true := by rw [fixed]; decide
  have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) ((312 : Word)+2))).aligned = true := by rw [fixed]; decide
  have read := fullImage_fresh_triple_read machine 312 fresh next owner aligned0 aligned1
  change PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
    (fullImageGcFreshCallEvents machine)
    [BusAccess.lowByte (fullImageFreshTripleWord machine 312),
     BusAccess.highByte (fullImageFreshTripleWord machine 312),
     BusAccess.lowByte (fullImageFreshTripleWord machine 314)]
    (fullImageGcFreshCallConsumed machine) machine.arch.memory at read
  rw [word,lowThird] at read
  exact {
    events := fullImageGcFreshCallEvents machine
    bytes := [0xe8,0xf5,0xff]
    decoded := fullImageGcFreshCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
