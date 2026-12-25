import SlispCompiler.Correctness.FullImageEvconSelectedCode
import SlispCompiler.Correctness.FullImageEvconSelectedPushData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvconSelectedPushDecoded : Decoded := {
  rawPrefixes := [], prefixAssessment := assessPrefixes []
  instruction := .push (.mem fullImageEvconSelectedPushEA)
  formValid := by decide, length := 2, remaining := [] }

/-- Fresh402 consumes actualalignedFF35,not an invented retained opcode. -/
def fullCompile_evcon_selected_push_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=402) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine 402) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evconSelected_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 402)=0xff := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 403)=0x35 := window 1 (by decide)
  have word : fullImageFreshTripleWord machine 402=0x35ff := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 402+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 403 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high];rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 402)).aligned=true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have read := fullImage_fresh_two_read true machine 402 fresh next owner aligned
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 402
    bytes := [0xff,0x35]
    decoded := fullImageEvconSelectedPushDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }


end SlispCompiler.Correctness
