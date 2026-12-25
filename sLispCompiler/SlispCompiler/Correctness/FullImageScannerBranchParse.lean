import SlispCompiler.Correctness.FullImageNativeCmpAxParse

/- Actual scanner branches, including JBE76, fetched events and same machine endpoint.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageScannerBranchKind where
  | equal | below | notSign | above | notEqual | sign | belowOrEqual
  deriving DecidableEq

namespace FullImageScannerBranchKind
def opcode : FullImageScannerBranchKind → Byte | .equal => 0x74 | .below => 0x72 | .notSign => 0x79 | .above => 0x77 | .notEqual => 0x75 | .sign => 0x78 | .belowOrEqual => 0x76
def condition : FullImageScannerBranchKind → Condition | .equal => .e | .below => .b | .notSign => .ns | .above => .a | .notEqual => .ne | .sign => .s | .belowOrEqual => .be
def coreCondition : FullImageScannerBranchKind → SectorLisp.X86.Condition | .equal => .equal | .below => .below | .notSign => .notSign | .above => .above | .notEqual => .notEqual | .sign => .sign | .belowOrEqual => .belowOrEqual
def coreInstruction (kind : FullImageScannerBranchKind) (displacement : Byte) : SectorLisp.X86.RuntimeCore.Instruction :=
  .base (.base (.core (.branch kind.coreCondition (SectorLisp.X86.signedByte displacement.toNat))))
def taken (kind : FullImageScannerBranchKind) (machine : ArchitecturalState) : Bool :=
  ControlFlow.conditionHolds machine.flags kind.condition
def decoded (kind : FullImageScannerBranchKind) (displacement : Byte) : Decoded := {
  rawPrefixes := [], prefixAssessment := assessPrefixes []
  instruction := .conditionalJump kind.condition displacement
  formValid := by cases kind <;> trivial
  length := 2, remaining := [] }
end FullImageScannerBranchKind

theorem fullImage_scanner_branch_decode (displacement : Byte) (kind : FullImageScannerBranchKind) :
    decode [kind.opcode,displacement]=.ok (kind.decoded displacement) := by cases kind <;> rfl

def fullImageScannerBranchConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageScannerBranchEvents (_displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) kind.opcode (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageScannerBranchBytes (displacement : Byte) (kind : FullImageScannerBranchKind) (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=kind.opcode ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=displacement

theorem fullImage_scanner_branch_read (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageScannerBranchBytes displacement kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageScannerBranchEvents displacement kind queued machine site) [kind.opcode,displacement]
      (fullImageScannerBranchConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=displacement at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageScannerBranchEvents,fullImageScannerBranchConsumed,Bool.false_eq_true,ite_false]
    by_cases even : site%2=0
    · simp only [even,ite_true]
      have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=true := by
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site)=true
        rw [fullImageCode_alignment machine site fixed (by omega)];simp [even]
      simpa only [low,high] using fullImage_fresh_two_read true machine (BitVec.ofNat 16 site) queue next owner aligned
    · simp only [even,ite_false]
      have parity : site%2=1 := by omega
      have odd : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=false := by
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site)=false
        rw [fullImageCode_alignment machine site fixed (by omega)];simp [parity]
      have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1))).aligned=true := by
        rw [cursor1]
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
        rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
      simpa only [fullImageFreshOddPairByte,cursor1,byte0,low1] using fullImage_fresh_odd_pair_read machine (BitVec.ofNat 16 site) queue next owner odd aligned
  · simp only [ite_true] at queue next
    simp only [fullImageScannerBranchEvents,fullImageScannerBranchConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageScannerBranchParsed (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageScannerBranchBytes displacement kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageScannerBranchConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageScannerBranchEvents displacement kind queued machine site
  bytes := [kind.opcode,displacement], decoded := (kind.decoded displacement)
  actualParse := fullImage_scanner_branch_decode displacement kind
  exhausted := rfl
  read := fullImage_scanner_branch_read displacement kind queued machine site bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_scanner_branch_read
