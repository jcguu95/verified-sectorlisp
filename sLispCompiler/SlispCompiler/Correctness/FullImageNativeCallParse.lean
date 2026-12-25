import SlispCompiler.Correctness.FullImageFreshOddTripleRead
import SlispCompiler.Correctness.FullImageGcDiBranchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/- Actual native CALL read/parse, fresh even/odd or queued opcode at odd site.
Aided by Muse Spark and Codex. -/
def fullImageNearCallDecoded (displacement : Word) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .callNear (.relative displacement)
  formValid := by trivial
  length := 3
  remaining := [] }

theorem fullImage_near_call_decode (displacement : Word) :
    SectorLisp.Intel8086.decode [0xe8,BusAccess.lowByte displacement,BusAccess.highByte displacement] =
      .ok (fullImageNearCallDecoded displacement) := by
  have computed : SectorLisp.Intel8086.decode
      [0xe8,BusAccess.lowByte displacement,BusAccess.highByte displacement] =
      .ok (fullImageNearCallDecoded (BitVec.ofNat 16
        ((BusAccess.lowByte displacement).toNat+256*(BusAccess.highByte displacement).toNat))) := rfl
  rw [fullImageWord_bytes_reconstruct] at computed
  exact computed


def fullImageNativeCallConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (site+1))
  else if site % 2 = 0 then fullImageFreshTripleConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddTripleConsumed machine (BitVec.ofNat 16 site)

def fullImageNativeCallEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageQueuedTripleEvents machine (BitVec.ofNat 16 (site+1)) 0xe8
  else if site % 2 = 0 then fullImageFreshTripleEvents machine (BitVec.ofNat 16 site)
  else fullImageFreshOddTripleEvents machine (BitVec.ofNat 16 site)

/-- Byte provenance is stated at the actual native code offsets. -/
def FullImageNativeCallBytes (machine : Machine) (site : Nat) (displacement : Word) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site)) = 0xe8 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1))) = BusAccess.lowByte displacement ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+2))) = BusAccess.highByte displacement

theorem fullImage_native_call_read (queued : Bool) (machine : Machine) (site : Nat) (displacement : Word)
    (bytes : FullImageNativeCallBytes machine site displacement)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : machine.prefetch.bytes = if queued then [0xe8] else [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageNativeCallEvents queued machine site)
      [0xe8,BusAccess.lowByte displacement,BusAccess.highByte displacement]
      (fullImageNativeCallConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have pair0 := fullImageCode_word_bytes machine site fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (site+1) fixed (by omega)
  have low0 := pair0.1.trans byte0
  have high0 := pair0.2.trans byte1
  have low1 := pair1.1.trans byte1
  have high1 := pair1.2.trans (by simpa only [Nat.add_assoc] using byte2)
  have low2 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+2))) = BusAccess.highByte displacement := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))).trans byte2
  have cursor1 : (BitVec.ofNat 16 site : Word)+1 = BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have cursor2 : (BitVec.ofNat 16 site : Word)+2 = BitVec.ofNat 16 (site+2) := BitVec.ofNat_add_ofNat site 2
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageNativeCallEvents,fullImageNativeCallConsumed,Bool.false_eq_true,ite_false]
    by_cases even : site % 2 = 0
    · simp only [even,ite_true]
      have aligned0 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned = true := by
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site) = true
        rw [fullImageCode_alignment machine site fixed (by omega)]; simp [even]
      have aligned2 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+2))).aligned = true := by
        rw [cursor2]
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+2)) = true
        rw [fullImageCode_alignment machine (site+2) fixed (by omega)]; simp [Nat.add_mod,even]
      have read := fullImage_fresh_triple_read machine (BitVec.ofNat 16 site) queue next owner aligned0 aligned2
      simpa only [cursor2,low0,high0,low2] using read
    · simp only [even,ite_false]
      have parity : site % 2 = 1 := by omega
      have odd : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned = false := by
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site) = false
        rw [fullImageCode_alignment machine site fixed (by omega)]; simp [parity]
      have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1))).aligned = true := by
        rw [cursor1]
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1)) = true
        rw [fullImageCode_alignment machine (site+1) fixed (by omega)]; simp [Nat.add_mod,parity]
      have read := fullImage_fresh_odd_triple_read machine (BitVec.ofNat 16 site) queue next owner odd aligned1
      simpa only [fullImageFreshOddPairByte,cursor1,byte0,low1,high1] using read
  · simp only [ite_true] at queue next
    simp only [fullImageNativeCallEvents,fullImageNativeCallConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned = true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1)) = true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)]; simp [Nat.add_mod,parity]
    have read := fullImage_queued_triple_read machine (BitVec.ofNat 16 (site+1)) (0xe8 : Byte) queue next owner aligned1
    simpa only [low1,high1] using read

def fullImageNativeCallParsed (queued : Bool) (machine : Machine) (site : Nat) (displacement : Word)
    (bytes : FullImageNativeCallBytes machine site displacement)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : machine.prefetch.bytes = if queued then [0xe8] else [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageNativeCallConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageNativeCallEvents queued machine site
  bytes := [0xe8,BusAccess.lowByte displacement,BusAccess.highByte displacement]
  decoded := fullImageNearCallDecoded displacement
  actualParse := fullImage_near_call_decode displacement
  exhausted := rfl
  read := fullImage_native_call_read queued machine site displacement bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness
