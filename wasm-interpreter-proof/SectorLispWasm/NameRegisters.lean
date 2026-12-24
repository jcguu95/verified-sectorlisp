import SectorLispWasm.PutRefinement

namespace SectorLisp.WasmBridge
open Wasm

/-- Clearing AL is exactly the original source replaceLow operation. -/
theorem replace_low_zero (word : X86.Word) :
    AssemblyPrinter.replaceLow word 0 = (word >>> 8) <<< 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [AssemblyPrinter.replaceLow,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change (256*(word.toNat/256)+0)%65536 = (word.toNat/256*256)%65536
  simp only [Nat.add_zero,Nat.mul_comm]

/-- The shipped mask clears only AL in the packed AX/DX pair. -/
theorem name_registers_clear (registers : AssemblyPrinter.PrintRegisters) :
    registerWord registers &&& (-256 : I32) =
      registerWord {registers with ax := AssemblyPrinter.replaceLow registers.ax 0} := by
  have mask : (-256 : I32) = (BitVec.allOnes 32) <<< 8 := by decide +kernel
  rw [mask]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [registerWord,replace_low_zero,BitVec.getLsbD_and,BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases low : i < 8
  · have word : i < 16 := by omega
    simp [low,word,bound]
  · have index : 8+(i-8) = i := by omega
    have left8 : i-8 < 32 := by omega
    have left16 : i-16 < 32 := by omega
    by_cases word : i < 16
    · simp [low,word,bound,index,left8]
    · simp [low,word,bound,index,left8,left16,BitVec.getLsbD_of_ge registers.ax i (by omega)]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.replace_low_zero
#print axioms SectorLisp.WasmBridge.name_registers_clear
