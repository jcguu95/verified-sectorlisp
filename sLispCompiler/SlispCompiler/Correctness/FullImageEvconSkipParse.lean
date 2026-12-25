import SlispCompiler.Correctness.FullImageEvconSkipCode
import SlispCompiler.Correctness.FullImageEvCadrMovParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

abbrev fullImageEvconSkipArch := fullImageEvCadrMovArch false
abbrev fullImageEvconSkipBeats := fullImageEvCadrMovBeats false
abbrev fullImageEvconSkipAddress := fullImageEvCadrMovAddress false
abbrev fullImageEvconSkipDecoded := fullImageEvCadrMovDecoded false

/-- Fresh388 consumes actualaligned8B39,not an invented retained opcode. -/
def fullCompile_evcon_skip_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=388) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine 388) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_evconSkip_originalWindow compiled runtime
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 388)=0x8b := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 389)=0x39 := window 1 (by decide)
  have word : fullImageFreshTripleWord machine 388=0x398b := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 388+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 389 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high];rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 388)).aligned=true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have read := fullImage_fresh_two_read true machine 388 fresh next owner aligned
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 388
    bytes := [0x8b,0x39]
    decoded := fullImageEvconSkipDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }


end SlispCompiler.Correctness
