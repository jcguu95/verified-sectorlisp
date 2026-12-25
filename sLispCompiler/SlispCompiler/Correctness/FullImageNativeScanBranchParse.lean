/- Native JNE proof interface extension. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageNativeCmpAxParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageNativeScanBranchKind where
  | equal | below | notSign | notEqual
  deriving DecidableEq

namespace FullImageNativeScanBranchKind
def opcode : FullImageNativeScanBranchKind → Byte | .equal => 0x74 | .below => 0x72 | .notSign => 0x79 | .notEqual => 0x75
def condition : FullImageNativeScanBranchKind → Condition | .equal => .e | .below => .b | .notSign => .ns | .notEqual => .ne
def coreCondition : FullImageNativeScanBranchKind → SectorLisp.X86.Condition | .equal => .equal | .below => .below | .notSign => .notSign | .notEqual => .notEqual
def coreInstruction (kind : FullImageNativeScanBranchKind) : SectorLisp.X86.RuntimeCore.Instruction :=
  .base (.base (.core (.branch kind.coreCondition (SectorLisp.X86.signedByte 3))))
def taken (kind : FullImageNativeScanBranchKind) (machine : ArchitecturalState) : Bool :=
  ControlFlow.conditionHolds machine.flags kind.condition
def decoded (kind : FullImageNativeScanBranchKind) : Decoded := {
  rawPrefixes := [], prefixAssessment := assessPrefixes []
  instruction := .conditionalJump kind.condition 3
  formValid := by cases kind <;> trivial
  length := 2, remaining := [] }
end FullImageNativeScanBranchKind

theorem fullImage_native_scan_branch_decode (kind : FullImageNativeScanBranchKind) :
    decode [kind.opcode,3]=.ok kind.decoded := by cases kind <;> rfl

def fullImageNativeScanBranchConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageNativeScanBranchEvents (kind : FullImageNativeScanBranchKind) (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) kind.opcode (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageNativeScanBranchBytes (kind : FullImageNativeScanBranchKind) (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=kind.opcode ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=3

theorem fullImage_native_scan_branch_read (kind : FullImageNativeScanBranchKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageNativeScanBranchBytes kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageNativeScanBranchEvents kind queued machine site) [kind.opcode,3]
      (fullImageNativeScanBranchConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=3 at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageNativeScanBranchEvents,fullImageNativeScanBranchConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageNativeScanBranchEvents,fullImageNativeScanBranchConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageNativeScanBranchParsed (kind : FullImageNativeScanBranchKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageNativeScanBranchBytes kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageNativeScanBranchConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageNativeScanBranchEvents kind queued machine site
  bytes := [kind.opcode,3], decoded := kind.decoded
  actualParse := fullImage_native_scan_branch_decode kind
  exhausted := rfl
  read := fullImage_native_scan_branch_read kind queued machine site bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_scan_branch_decode
