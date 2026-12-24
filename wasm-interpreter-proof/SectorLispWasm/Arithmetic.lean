import SectorLispWasm.Execution

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

theorem add_step (s : StoreRecord) (f : Frame) (a b : I32) :
    Reduce s f [const32 a,const32 b,.basic (.binop .i32 (.i .add))]
      s f [const32 (a+b)] :=
  .simple (.binopSuccess rfl rfl rfl rfl)

theorem sub_step (s : StoreRecord) (f : Frame) (a b : I32) :
    Reduce s f [const32 a,const32 b,.basic (.binop .i32 (.i .sub))]
      s f [const32 (a-b)] :=
  .simple (.binopSuccess rfl rfl rfl rfl)

theorem mul_step (s : StoreRecord) (f : Frame) (a b : I32) :
    Reduce s f [const32 a,const32 b,.basic (.binop .i32 (.i .mul))]
      s f [const32 (a*b)] :=
  .simple (.binopSuccess rfl rfl rfl rfl)

/-- Word arithmetic in alloc is exactly the encoded physical address formula. -/
theorem alloc_address_word (next : Nat) :
    (65536 : I32) + BitVec.ofNat 32 next * 8 = BitVec.ofNat 32 (cellAddress next) := by
  change BitVec.ofNat 32 65536 + BitVec.ofNat 32 next * BitVec.ofNat 32 8 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  simp only [cellAddress, Nat.mul_comm]

/-- Word arithmetic in alloc's return is exactly the encoded cell pointer. -/
theorem alloc_pointer_word (next : Nat) :
    (32768 : I32) + BitVec.ofNat 32 next * 4 = runtimeWord (.cell next) := by
  change BitVec.ofNat 32 32768 + BitVec.ofNat 32 next * BitVec.ofNat 32 4 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  simp only [runtimeWord, SlispCompiler.pointerWord, Nat.mul_comm]

/-- The explicit physical-address bound prevents word arithmetic from wrapping. -/
theorem alloc_address_nowrap (next : Nat) (fits : cellAddress next < 4294967296) :
    ((65536 : I32) + BitVec.ofNat 32 next * 8).toNat = cellAddress next := by
  rw [alloc_address_word]
  exact Nat.mod_eq_of_lt fits

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.add_step
#print axioms SectorLisp.WasmBridge.sub_step
#print axioms SectorLisp.WasmBridge.mul_step
#print axioms SectorLisp.WasmBridge.alloc_address_word
#print axioms SectorLisp.WasmBridge.alloc_pointer_word
#print axioms SectorLisp.WasmBridge.alloc_address_nowrap
