import SlispCompiler.Correctness.FullImageEvlisDispatch223
import SlispCompiler.Correctness.FullImageGcFreshPushData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvlisHeadPushDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.push (.mem fullImageGcFreshPushEA),formValid:=by decide,length:=2,remaining:=[] }
/-- PUSH227 consumes the actual retainedFF and aligned31/8B refill. -/
def fullCompile_evlis_head_push_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0xff]) (next : machine.prefetch.nextOffset=228) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 228 0x8b31) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evlisPrelude_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 228)=0x31 := window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 229)=0x8b := window 2 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 228)=0x8b31 := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 228+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 229 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact {
    events := fullImageGcPairEvents machine 228 0xff 0x8b31
    bytes := [0xff,0x31]
    decoded := fullImageEvlisHeadPushDecoded
    actualParse := rfl
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }

end SlispCompiler.Correctness
