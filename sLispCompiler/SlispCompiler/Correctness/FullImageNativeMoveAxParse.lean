import SlispCompiler.Correctness.FullImageFreshOddTripleRead
import SlispCompiler.Correctness.FullImageGcDiBranchEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeMoveAxDecoded (immediate : Word) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .ax) (.immediate immediate)
  formValid := by trivial
  length := 3
  remaining := [] }

theorem fullImage_native_move_ax_decode (immediate : Word) :
    decode [0xb8,BusAccess.lowByte immediate,BusAccess.highByte immediate]=.ok (fullImageNativeMoveAxDecoded immediate) := by
  have computed : decode [0xb8,BusAccess.lowByte immediate,BusAccess.highByte immediate]=
      .ok (fullImageNativeMoveAxDecoded (BitVec.ofNat 16 ((BusAccess.lowByte immediate).toNat+256*(BusAccess.highByte immediate).toNat))) := rfl
  rw [fullImageWord_bytes_reconstruct] at computed
  exact computed

def fullImageNativeMoveAxConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (site+1))
  else if site % 2 = 0 then fullImageFreshTripleConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddTripleConsumed machine (BitVec.ofNat 16 site)

def fullImageNativeMoveAxEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageQueuedTripleEvents machine (BitVec.ofNat 16 (site+1)) 0xb8
  else if site % 2 = 0 then fullImageFreshTripleEvents machine (BitVec.ofNat 16 site)
  else fullImageFreshOddTripleEvents machine (BitVec.ofNat 16 site)

/-- Byte provenance is stated at the actual native code offsets. -/
def FullImageNativeMoveAxBytes (machine : Machine) (site : Nat) (immediate : Word) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site)) = 0xb8 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1))) = BusAccess.lowByte immediate ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+2))) = BusAccess.highByte immediate

theorem fullImage_native_move_ax_read (queued : Bool) (machine : Machine) (site : Nat) (immediate : Word)
    (bytes : FullImageNativeMoveAxBytes machine site immediate)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : machine.prefetch.bytes = if queued then [0xb8] else [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageNativeMoveAxEvents queued machine site)
      [0xb8,BusAccess.lowByte immediate,BusAccess.highByte immediate]
      (fullImageNativeMoveAxConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1,byte2⟩ := bytes
  have pair0 := fullImageCode_word_bytes machine site fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (site+1) fixed (by omega)
  have low0 := pair0.1.trans byte0
  have high0 := pair0.2.trans byte1
  have low1 := pair1.1.trans byte1
  have high1 := pair1.2.trans (by simpa only [Nat.add_assoc] using byte2)
  have low2 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+2))) = BusAccess.highByte immediate := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))).trans byte2
  have cursor1 : (BitVec.ofNat 16 site : Word)+1 = BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have cursor2 : (BitVec.ofNat 16 site : Word)+2 = BitVec.ofNat 16 (site+2) := BitVec.ofNat_add_ofNat site 2
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageNativeMoveAxEvents,fullImageNativeMoveAxConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageNativeMoveAxEvents,fullImageNativeMoveAxConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned1 : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned = true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1)) = true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)]; simp [Nat.add_mod,parity]
    have read := fullImage_queued_triple_read machine (BitVec.ofNat 16 (site+1)) (0xb8 : Byte) queue next owner aligned1
    simpa only [low1,high1] using read

def fullImageNativeMoveAxParsed (queued : Bool) (machine : Machine) (site : Nat) (immediate : Word)
    (bytes : FullImageNativeMoveAxBytes machine site immediate)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : machine.prefetch.bytes = if queued then [0xb8] else [])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageNativeMoveAxConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageNativeMoveAxEvents queued machine site
  bytes := [0xb8,BusAccess.lowByte immediate,BusAccess.highByte immediate]
  decoded := fullImageNativeMoveAxDecoded immediate
  actualParse := fullImage_native_move_ax_decode immediate
  exhausted := rfl
  read := fullImage_native_move_ax_read queued machine site immediate bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness
