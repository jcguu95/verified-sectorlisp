import SlispCompiler.Correctness.FullImageNativeTwoRead
import SlispCompiler.Correctness.FullImageConsStoreData
import SlispCompiler.Correctness.FullImageGcFinishToAllocationEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageConsAllocationPairKind where
  | xchg | first | second
  deriving DecidableEq
namespace FullImageConsAllocationPairKind
def offset : FullImageConsAllocationPairKind → Nat | .xchg => 0 | .first => 2 | .second => 4
def opcode : FullImageConsAllocationPairKind → Byte | .xchg => 0x87 | _ => 0x89
def modrm : FullImageConsAllocationPairKind → Byte | .xchg => 0xf9 | .first => 0x0d | .second => 0x01
def instruction : FullImageConsAllocationPairKind → Instruction
  | .xchg => .xchg .word (.reg .cx) (.reg .di)
  | .first => .mov .word (.mem (fullImageConsStoreEA false)) (.operand (.reg .cx))
  | .second => .mov .word (.mem (fullImageConsStoreEA true)) (.operand (.reg .ax))
def coreInstruction : FullImageConsAllocationPairKind → SectorLisp.X86.RuntimeCore.Instruction
  | .xchg => nativeConsAllocationXchgInstruction
  | .first => nativeConsAllocationFirstStoreInstruction
  | .second => nativeConsAllocationSecondStoreInstruction
def decoded (kind : FullImageConsAllocationPairKind) : Decoded := {
  rawPrefixes := [], prefixAssessment := assessPrefixes [], instruction := kind.instruction
  formValid := by cases kind <;> trivial, length := 2, remaining := [] }
end FullImageConsAllocationPairKind

/-- Real successful assembly gives all nine allocation bytes and raw246's
relocation binding. The runtime jump target is resolved, not fabricated. -/
theorem fullCompile_cons_allocation_code {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (found : lookupLabel image.labels 6 = .ok target) :
    target+33 ≤ 65536 ∧ NativeConsAllocationLoaded image machine.arch target := by
  obtain ⟨chosen,tail,chosenFound,tailFound,baseBound,bytes⟩ := fullCompile_nativeConsAllocationCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  have sameTail : tail = 246 := by
    rw [fullCompile_rawLabel246 compiled] at tailFound;exact Except.ok.inj tailFound.symm
  subst tail
  have size := congrArg List.length bytes
  simp [nativeConsAllocationBytes,relativeBytes,wordBytes] at size
  have bound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  exact ⟨by change min 9 (image.code.length-((target-image.layout.codeStart)+12+12)) = 9 at size;omega,
    nativeConsAllocationLoaded_of_code baseBound bytes code⟩

/-- Fetch provenance for each pair includes the high byte retained by the
odd aligned refill. No queued byte is synthesized from RAM. -/
def fullCompile_cons_allocation_pair_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageConsAllocationPairKind) (queued : Bool)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target)
    (queue : machine.prefetch.bytes = if queued then [kind.opcode] else [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+24+kind.offset)+(if queued then 1 else 0))
    (owner : machine.busOwner = .cpu)
    (queuedOdd : queued = true → (target+24+kind.offset)%2 = 1) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageNativeTwoConsumed queued machine (BitVec.ofNat 16 (target+24+kind.offset))) machine.arch.memory machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullCompile_cons_allocation_code compiled code found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have first : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+24+kind.offset))) = kind.opcode := by
    rw [cs]
    have byte := loaded kind.offset kind.opcode (by cases kind <;> simp [FullImageConsAllocationPairKind.offset,
      FullImageConsAllocationPairKind.opcode,nativeConsAllocationBytes])
    exact byte
  have second : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+24+kind.offset+1))) = kind.modrm := by
    rw [cs]
    have byte := loaded (kind.offset+1) kind.modrm (by cases kind <;> simp [FullImageConsAllocationPairKind.offset,
      FullImageConsAllocationPairKind.modrm,nativeConsAllocationBytes])
    simpa only [show (Full.stackGuard.map Asm.size).sum = 12 by rfl,
      show target+12+12+(kind.offset+1) = target+24+kind.offset+1 by omega] using byte
  have pair := fullImageCode_word_bytes machine (target+24+kind.offset) fixed (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega)
  have nextPair := fullImageCode_word_bytes machine (target+24+kind.offset+1) fixed (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega)
  have plus : (BitVec.ofNat 16 (target+24+kind.offset) : Word)+1 = BitVec.ofNat 16 (target+24+kind.offset+1) := BitVec.ofNat_add_ofNat _ _
  have odd : queued = true → fullImageNativeTwoAligned machine (BitVec.ofNat 16 (target+24+kind.offset)) = false := by
    intro q
    change fullImageGcGuardCodeAligned machine _ = false
    rw [fullImageCode_alignment machine _ fixed (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega)]
    simp [queuedOdd q]
  have alignedNext : fullImageNativeTwoAligned machine (BitVec.ofNat 16 (target+24+kind.offset)) = false →
      fullImageNativeTwoAligned machine ((BitVec.ofNat 16 (target+24+kind.offset) : Word)+1) = true := by
    intro noAlign
    change fullImageGcGuardCodeAligned machine _ = false at noAlign
    rw [fullImageCode_alignment machine _ fixed (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega)] at noAlign
    change fullImageGcGuardCodeAligned machine _ = true
    rw [plus,fullImageCode_alignment machine _ fixed (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega)]
    have parity := of_decide_eq_false noAlign
    have even : (target+24+kind.offset+1)%2 = 0 := by omega
    simp [even]
  exact {
    events := fullImageNativeTwoEvents queued machine (BitVec.ofNat 16 (target+24+kind.offset)) kind.opcode
    bytes := [kind.opcode,kind.modrm]
    decoded := kind.decoded
    actualParse := by cases kind <;> rfl
    exhausted := rfl
    read := fullImage_native_two_read queued machine _ kind.opcode kind.modrm queue next owner odd alignedNext first
      (pair.2.trans second) (by rw [plus];exact nextPair.1.trans second) }

end SlispCompiler.Correctness
