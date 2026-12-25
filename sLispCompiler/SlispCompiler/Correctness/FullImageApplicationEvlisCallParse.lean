import SlispCompiler.Correctness.FullImageGcFreshPairParse
import SlispCompiler.Correctness.FullImageEvalApplicationPrelude429
import SlispCompiler.Correctness.FullImageRamNearCallData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageApplicationEvlisCallDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative 0xff2c)
  formValid := by trivial
  length := 3
  remaining := [] }

def fullImageApplicationEvlisCallConsumed (machine : Machine) : Machine :=
  fullImageFreshTripleConsumed machine 432

def fullImageApplicationEvlisCallEvents (machine : Machine) : List PrefetchBus.Event :=
  fullImageFreshTripleEvents machine 432

/-- The third-byte refill retains the actual raw435 high byte, whose value
is unrestricted; only E8/2C/FF belongs to this decoded CALL. -/
def fullCompile_application_evlis_call_parsed {text : String} {image : Image}
    {machine : Machine} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 432)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageApplicationEvlisCallConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evalApplicationPrelude_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 432) = 0xe8 := by
    simpa [show SectorLisp.X86.binaryByte 432 = 232 by rfl] using window 3 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 433) = 0x2c := by
    simpa [show SectorLisp.X86.binaryByte 433 = 44 by rfl] using window 4 (by decide)
  have third : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 434) = 0xff := by
    simpa [show SectorLisp.X86.binaryByte 434 = 255 by rfl] using window 5 (by decide)
  have word : fullImageFreshTripleWord machine 432 = 0x2ce8 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 432+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 433 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [low,high]; rfl
  have lowThird : BusAccess.lowByte (fullImageFreshTripleWord machine 434) = 0xff := by
    exact (fullImageRam_read16_lowByte _ _).trans (by rw [cs]; exact third)
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 432)).aligned = true := by rw [fixed]; decide
  have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) ((432 : Word)+2))).aligned = true := by rw [fixed]; decide
  have read := fullImage_fresh_triple_read machine 432 fresh next owner aligned0 aligned1
  change PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
    (fullImageApplicationEvlisCallEvents machine)
    [BusAccess.lowByte (fullImageFreshTripleWord machine 432),
     BusAccess.highByte (fullImageFreshTripleWord machine 432),
     BusAccess.lowByte (fullImageFreshTripleWord machine 434)]
    (fullImageApplicationEvlisCallConsumed machine) machine.arch.memory at read
  rw [word,lowThird] at read
  exact {
    events := fullImageApplicationEvlisCallEvents machine
    bytes := [0xe8,0x2c,0xff]
    decoded := fullImageApplicationEvlisCallDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }

end SlispCompiler.Correctness
