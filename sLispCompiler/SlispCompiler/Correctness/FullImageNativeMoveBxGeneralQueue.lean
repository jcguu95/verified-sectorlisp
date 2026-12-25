/- Concrete MOV BX immediate event proof for the actual native prologue.
   Derived from the read exact MOV AX source with changed opcode/register.
   The AX call-pre execution wrapper is intentionally not copied because BX
   establishes its initial value before that contract.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageNativeMoveBxQueue
/- RAM-derived fresh and queued MOV AX successor for native CALL334.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
/-- Fresh and queued MOV AX both expose the actual RAM successor; a queued
opcode is permitted only at its genuine odd native address. -/
theorem fullImage_native_move_bx_queue (queued : Bool) (machine : Machine)
    (site : Nat) (opcode : Byte)
    (fixed : machine.arch.segments .cs = 0x2000) (bound : site+4≤65536)
    (oddQueued : queued=true → site%2=1)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3))) = opcode) :
    (fullImageNativeMoveBxConsumed queued machine site).prefetch.bytes =
      (if site%2=0 then [opcode] else []) ∧
    (fullImageNativeMoveBxConsumed queued machine site).prefetch.nextOffset =
      BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  cases queued
  · exact fullImage_native_move_bx_fresh_queue machine site opcode fixed bound nextByte
  · have parity := oddQueued rfl
    have notEven : ¬ site%2=0 := by omega
    have cursor : (BitVec.ofNat 16 (site+1) : Word)+2 = BitVec.ofNat 16 (site+3) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (n := 16) (site+1) 2
    simp only [fullImageNativeMoveBxConsumed,ite_true,notEven,ite_false,Nat.add_zero,
      fullImageFreshTwoConsumed,cursor]
    exact ⟨trivial,trivial⟩

theorem fullImage_native_move_bx_returned_queue (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory) (site : Nat)
    (immediate : Word) (opcode : Byte)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+4≤65536)
    (oddQueued : queued=true → site%2=1)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3))) = opcode) :
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.prefetch.bytes =
      (if site%2=0 then [opcode] else []) ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) := by
  rw [(fullImage_native_move_bx_returned_frame profiles queued site immediate before).2.1]
  exact fullImage_native_move_bx_queue queued before.bus.machine site opcode fixed bound oddQueued nextByte

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_queue
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_queue
