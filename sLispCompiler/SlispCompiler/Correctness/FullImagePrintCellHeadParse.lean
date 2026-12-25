import SlispCompiler.Correctness.FullImagePrintRuntimeProvenance
import SlispCompiler.Correctness.FullImagePrintCellHeadAction

/- Actual printer cell MOV126; aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Fresh126 consumes actual aligned8B34,not an invented retained opcode. -/
def fullCompile_print_cell_head_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=126) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine 126) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_print_body_originalWindow (offset:=126) (length:=2) compiled runtime (Or.inl ⟨by decide,by decide⟩)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 126)=0x8b := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 127)=0x34 := window 1 (by decide)
  have word : fullImageFreshTripleWord machine 126=0x348b := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 126+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 127 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high];rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 126)).aligned=true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have read := fullImage_fresh_two_read true machine 126 fresh next owner aligned
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 126
    bytes := [0x8b,0x34]
    decoded := fullImagePrintCellHeadDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }


end SlispCompiler.Correctness
