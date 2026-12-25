import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageGcFreshMovData

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageGcFreshPairKind where
  | push | mov
  deriving DecidableEq

namespace FullImageGcFreshPairKind
def offset : FullImageGcFreshPairKind → Nat | .push => 308 | .mov => 310
def bytes (kind : FullImageGcFreshPairKind) : List Byte :=
  [BitVec.ofNat 8 (SectorLisp.X86.binaryByte kind.offset),
   BitVec.ofNat 8 (SectorLisp.X86.binaryByte (kind.offset+1))]
def instruction : FullImageGcFreshPairKind → Instruction
  | .push => .push (.mem fullImageGcFreshPushEA)
  | .mov => .mov .word (.reg .di) (.operand (.mem fullImageGcFreshMovEA))
def arch (kind : FullImageGcFreshPairKind) (st : ArchitecturalState) : ArchitecturalState :=
  match kind with | .push => gcFresh308After st | .mov => gcFresh310After st
def decoded (kind : FullImageGcFreshPairKind) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := kind.instruction
  formValid := by cases kind <;> trivial
  length := 2
  remaining := [] }
end FullImageGcFreshPairKind

theorem fullImageGc_fresh_pair_decode (kind : FullImageGcFreshPairKind) :
    decode kind.bytes = .ok kind.decoded := by cases kind <;> rfl

/-- Both fetched bytes are the successful compiler's original runtime bytes. -/
theorem fullCompile_gc_fresh_pair_word {text : String} {image : Image}
    {machine : Machine} (kind : FullImageGcFreshPairKind)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 kind.offset) =
      BitVec.ofNat 16 (SectorLisp.X86.binaryByte kind.offset+
        256*SectorLisp.X86.binaryByte (kind.offset+1)) := by
  have window := fullCompile_gcFresh_originalWindow compiled runtime
  have low := window (kind.offset-308) (by cases kind <;> decide)
  have high := window (kind.offset+1-308) (by cases kind <;> decide)
  have indexes : 308+(kind.offset-308) = kind.offset ∧
      308+(kind.offset+1-308) = kind.offset+1 := by cases kind <;> decide
  rw [indexes.1] at low
  rw [indexes.2] at high
  unfold fullImageFreshTripleWord SectorLisp.X86.read16
  rw [cs]
  have adjacent : SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 kind.offset)+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (kind.offset+1)) := by
    rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]
    cases kind <;> decide
  rw [adjacent,low,high]
  cases kind <;> rfl

def fullCompile_gc_fresh_pair_parsed {text : String} {image : Image}
    {machine : Machine} (kind : FullImageGcFreshPairKind)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 kind.offset)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageFreshTwoConsumed machine (BitVec.ofNat 16 kind.offset))
      machine.arch.memory machine.arch.memory := by
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) (BitVec.ofNat 16 kind.offset))).aligned = true := by
    rw [fixed]
    cases kind <;> decide
  have read := fullImage_fresh_two_read true machine (BitVec.ofNat 16 kind.offset)
    fresh next owner aligned
  rw [fullCompile_gc_fresh_pair_word kind compiled runtime cs] at read
  have actual : PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshTwoEvents true machine (BitVec.ofNat 16 kind.offset)) kind.bytes
      (fullImageFreshTwoConsumed machine (BitVec.ofNat 16 kind.offset)) machine.arch.memory := by
    cases kind <;> exact read
  exact {
    events := fullImageFreshTwoEvents true machine (BitVec.ofNat 16 kind.offset)
    bytes := kind.bytes
    decoded := kind.decoded
    actualParse := fullImageGc_fresh_pair_decode kind
    exhausted := rfl
    read := actual }

end SlispCompiler.Correctness
