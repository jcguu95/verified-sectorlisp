import SlispCompiler.Correctness.FullImageEvCadrMovParse
import SlispCompiler.Correctness.FullImageAssocCode

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAssocValueDecoded := fullImageEvCadrMovDecoded true
def fullImageAssocValueArch (before : ArchitecturalState) := fullImageEvCadrMovArch true before

def fullCompile_assoc_value_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0x8b]) (next : machine.prefetch.nextOffset=386) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 386 0xc305) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=385) (length:=3) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 386)=0x05 := window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 387)=0xc3 := window 2 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 386)=0xc305 := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 386+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 387 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact {
    events:=fullImageGcPairEvents machine 386 0x8b 0xc305
    bytes:=[0x8b,0x05]
    decoded:=fullImageAssocValueDecoded
    actualParse:=rfl
    exhausted:=rfl
    read:=fullImageGc_queued_pair queued next owner (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }

end SlispCompiler.Correctness
