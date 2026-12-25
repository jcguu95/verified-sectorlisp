import SlispCompiler.Correctness.FullImageNativeMoveDiFrames

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The successor opcode comes from RAM, including the speculative high byte. -/
theorem fullImage_native_move_di_fresh_queue (machine : Machine) (site : Nat) (opcode : Byte)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+4≤65536)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3))) = opcode) :
    (fullImageNativeMoveDiConsumed false machine site).prefetch.bytes =
      (if site%2=0 then [opcode] else []) ∧
    (fullImageNativeMoveDiConsumed false machine site).prefetch.nextOffset =
      BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  have cursor2 : (BitVec.ofNat 16 site : Word)+2 = BitVec.ofNat 16 (site+2) := BitVec.ofNat_add_ofNat site 2
  have cursor4 : (BitVec.ofNat 16 (site+2) : Word)+2 = BitVec.ofNat 16 (site+4) := BitVec.ofNat_add_ofNat (site+2) 2
  have cursor1 : (BitVec.ofNat 16 site : Word)+1 = BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have cursor3 : (BitVec.ofNat 16 (site+1) : Word)+2 = BitVec.ofNat 16 (site+3) := BitVec.ofNat_add_ofNat (site+1) 2
  have high := (fullImageCode_word_bytes machine (site+2) fixed bound).2
  have byte : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+2)))=opcode :=
    high.trans (by simpa only [Nat.add_assoc] using nextByte)
  by_cases even : site%2=0
  · simp only [fullImageNativeMoveDiConsumed,Bool.false_eq_true,ite_false,even,ite_true,
      fullImageFreshTripleConsumed,cursor2,cursor4,byte]
    exact ⟨trivial,trivial⟩
  · simp only [fullImageNativeMoveDiConsumed,Bool.false_eq_true,ite_false,even,
      fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      Prefetch.consume,cursor1,cursor3,Nat.add_zero]
    exact ⟨trivial,trivial⟩

/-- Retirement retains the same RAM-derived successor opcode and cursor. -/
theorem fullImage_native_move_di_returned_fresh_queue (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (site : Nat) (immediate : Word) (opcode : Byte)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+4≤65536)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3))) = opcode) :
    (fullImageNativeMoveDiReturned false profiles site immediate before).bus.machine.prefetch.bytes =
      (if site%2=0 then [opcode] else []) ∧
    (fullImageNativeMoveDiReturned false profiles site immediate before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  rw [(fullImage_native_move_di_returned_frame profiles false site immediate before).2.1]
  exact fullImage_native_move_di_fresh_queue before.bus.machine site opcode fixed bound nextByte


/-- Fresh and queued MOV DI both expose the actual RAM successor; a queued
opcode is permitted only at its genuine odd native address. -/
theorem fullImage_native_move_di_queue (queued : Bool) (machine : Machine)
    (site : Nat) (opcode : Byte)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+4≤65536)
    (oddQueued : queued=true → site%2=1)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3))) = opcode) :
    (fullImageNativeMoveDiConsumed queued machine site).prefetch.bytes =
      (if site%2=0 then [opcode] else []) ∧
    (fullImageNativeMoveDiConsumed queued machine site).prefetch.nextOffset =
      BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  cases queued
  · exact fullImage_native_move_di_fresh_queue machine site opcode fixed bound nextByte
  · have parity := oddQueued rfl
    have notEven : ¬ site%2=0 := by omega
    have cursor : (BitVec.ofNat 16 (site+1) : Word)+2 = BitVec.ofNat 16 (site+3) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (n := 16) (site+1) 2
    simp only [fullImageNativeMoveDiConsumed,ite_true,notEven,ite_false,Nat.add_zero,
      fullImageFreshTwoConsumed,cursor]
    exact ⟨trivial,trivial⟩

theorem fullImage_native_move_di_returned_queue (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory) (site : Nat)
    (immediate : Word) (opcode : Byte)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+4≤65536)
    (oddQueued : queued=true → site%2=1)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3))) = opcode) :
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.prefetch.bytes =
      (if site%2=0 then [opcode] else []) ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  rw [(fullImage_native_move_di_returned_frame profiles queued site immediate before).2.1]
  exact fullImage_native_move_di_queue queued before.bus.machine site opcode fixed bound oddQueued nextByte

end SlispCompiler.Correctness
