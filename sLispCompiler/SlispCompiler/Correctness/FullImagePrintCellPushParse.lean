import SlispCompiler.Correctness.FullImagePrintRuntimeProvenance
import SlispCompiler.Correctness.FullImagePrintCellPushData

/- Actual printer cell PUSH124; aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImagePrintCellPushDecoded : Decoded := {
  rawPrefixes := [], prefixAssessment := assessPrefixes []
  instruction := .push (.mem fullImagePrintCellPushEA)
  formValid := by decide, length := 2, remaining := [] }

/-- Fresh124 consumes actual alignedFF30,not an invented retained opcode. -/
def fullCompile_print_cell_push_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=124) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine 124) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_print_body_originalWindow (offset:=124) (length:=2) compiled runtime (Or.inl ⟨by decide,by decide⟩)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 124)=0xff := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 125)=0x30 := window 1 (by decide)
  have word : fullImageFreshTripleWord machine 124=0x30ff := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 124+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 125 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high];rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 124)).aligned=true := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have read := fullImage_fresh_two_read true machine 124 fresh next owner aligned
  rw [word] at read
  exact {
    events := fullImageFreshTwoEvents true machine 124
    bytes := [0xff,0x30]
    decoded := fullImagePrintCellPushDecoded
    actualParse := rfl
    exhausted := rfl
    read := read }


end SlispCompiler.Correctness
