import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport
import SlispCompiler.Correctness.FullImageGcAddWordArithmetic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcAdjustSite (isAdd : Bool) : Word := if isAdd then 326 else 324
def fullImageGcAdjustReg (isAdd : Bool) : SectorLisp.X86.Reg := if isAdd then .dx else .si
def fullImageGcAdjustOperation (isAdd : Bool) : AluOperation := if isAdd then .add else .sub
def fullImageGcAdjustCoreOperation (isAdd : Bool) : SectorLisp.X86.AluOperation := if isAdd then .add else .sub
def fullImageGcAdjustOpcode (isAdd : Bool) : Byte := if isAdd then 0x01 else 0x29
def fullImageGcAdjustModrm (isAdd : Bool) : Byte := if isAdd then 0xd0 else 0xf0
def fullImageGcAdjustDecoded (isAdd : Bool) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .alu (fullImageGcAdjustOperation isAdd) .word (.reg .ax) (.operand (.reg (fullImageGcAdjustReg isAdd)))
  formValid := by cases isAdd <;> trivial,length := 2,remaining := [] }

/-- Actual patched-runtime provenance supplies the complete SUB/ADD word. -/
theorem fullCompile_gc_adjust_words {text : String} {image : Image} {machine : Machine}
    (isAdd : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    BusAccess.lowByte (fullImageFreshTripleWord machine (fullImageGcAdjustSite isAdd)) = fullImageGcAdjustOpcode isAdd ∧
    BusAccess.highByte (fullImageFreshTripleWord machine (fullImageGcAdjustSite isAdd)) = fullImageGcAdjustModrm isAdd := by
  have window := fullCompile_gcAdjust_originalWindow compiled runtime
  have fixed : machine.arch.segments .cs = 0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  cases isAdd
  all_goals
    constructor
    · rw [fullImageFreshTripleWord,fullImageRam_read16_lowByte,cs]
      first | exact window 0 (by decide) | exact window 2 (by decide)
    · rw [fullImageFreshTripleWord,fullImageRam_read16_highByte,cs]
      first
      | rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (fullImageGcAdjustSite false)+1 =
          SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 325 by
            rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
        exact window 1 (by decide)
      | rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (fullImageGcAdjustSite true)+1 =
          SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 327 by
            rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
        exact window 3 (by decide)

def fullCompile_gc_adjust_parsed {text : String} {image : Image} {machine : Machine}
    (isAdd : Bool) (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = fullImageGcAdjustSite isAdd)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine (fullImageGcAdjustSite isAdd))
      machine.arch.memory machine.arch.memory := by
  obtain ⟨low,high⟩ := fullCompile_gc_adjust_words isAdd compiled runtime cs
  have read := fullImage_fresh_two_read true machine (fullImageGcAdjustSite isAdd) fresh next owner (by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];cases isAdd <;> decide)
  exact {
    events := fullImageFreshTwoEvents true machine (fullImageGcAdjustSite isAdd)
    bytes := [fullImageGcAdjustOpcode isAdd,fullImageGcAdjustModrm isAdd]
    decoded := fullImageGcAdjustDecoded isAdd
    actualParse := by cases isAdd <;> rfl
    exhausted := rfl
    read := by simpa only [low,high] using read }

end SlispCompiler.Correctness
