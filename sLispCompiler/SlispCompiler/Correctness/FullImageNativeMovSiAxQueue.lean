import SlispCompiler.Correctness.FullImageNativeMovSiAxFrames

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The next native LOAD opcode is fetched from RAM, including when the MOV
opcode itself was retained by the preceding PUSH. -/
theorem fullImage_native_mov_si_ax_queue (queued : Bool) (machine : Machine)
    (site : Nat) (opcode : Byte) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+3≤65536) (oddQueued : queued=true → site%2=1)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+2)))=opcode) :
    (fullImageNativeMovSiAxConsumed queued machine site).prefetch.bytes=
      (if site%2=1 then [opcode] else []) ∧
    (fullImageNativeMovSiAxConsumed queued machine site).prefetch.nextOffset=
      BitVec.ofNat 16 (site+2+(if site%2=1 then 1 else 0)) := by
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have cursor2 : (BitVec.ofNat 16 site : Word)+2=BitVec.ofNat 16 (site+2) := BitVec.ofNat_add_ofNat site 2
  have cursor3 : (BitVec.ofNat 16 (site+1) : Word)+2=BitVec.ofNat 16 (site+3) := BitVec.ofNat_add_ofNat (site+1) 2
  have high : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=opcode :=
    (fullImageCode_word_bytes machine (site+1) fixed (by omega)).2.trans (by simpa [Nat.add_assoc] using nextByte)
  cases queued
  · by_cases even : site%2=0
    · have notOdd : site%2≠1 := by omega
      simp only [fullImageNativeMovSiAxConsumed,Bool.false_eq_true,ite_false,even,ite_true,
        fullImageFreshTwoConsumed,cursor2,notOdd,Nat.add_zero]
      constructor <;> first | rfl | trivial
    · have odd : site%2=1 := by omega
      simp only [fullImageNativeMovSiAxConsumed,Bool.false_eq_true,ite_false,even,odd,ite_true,
        fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,cursor1,cursor3,high]
      constructor <;> first | rfl | trivial
  · have odd := oddQueued rfl
    simp only [fullImageNativeMovSiAxConsumed,ite_true,odd,fullImageGcPairConsumed,
      Prefetch.consume,cursor3,high]
    constructor <;> first | rfl | trivial

theorem fullImage_native_mov_si_ax_returned_queue (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (site : Nat) (opcode : Byte)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (oddQueued : queued=true → site%2=1)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+2)))=opcode) :
    (fullImageNativeMovSiAxReturned queued profiles site before).bus.machine.prefetch.bytes=
      (if site%2=1 then [opcode] else []) ∧
    (fullImageNativeMovSiAxReturned queued profiles site before).bus.machine.prefetch.nextOffset=
      BitVec.ofNat 16 (site+2+(if site%2=1 then 1 else 0)) := by
  rw [(fullImage_native_mov_si_ax_returned_frame profiles queued site before).2.1]
  exact fullImage_native_mov_si_ax_queue queued before.bus.machine site opcode fixed bound oddQueued nextByte

end SlispCompiler.Correctness
