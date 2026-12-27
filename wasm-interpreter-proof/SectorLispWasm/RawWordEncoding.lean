import SlispCompiler.Wasm.Representation

namespace SectorLisp.WasmBridge.RepairedReader
open SlispCompiler.Wasm

/-- The existing pointer decoder retains the entire accepted unsigned word.
    This asserts encodability, not allocation or liveness of a cell. -/
theorem decoded_word_identity {word : Nat} {pointer : Ptr}
    (decoded : decodePointer word = some pointer) :
    Encodable pointer ∧ SlispCompiler.pointerWord pointer = word := by
  unfold decodePointer at decoded
  split at decoded
  · rename_i atom
    have same := Option.some.inj decoded
    subst pointer
    exact ⟨atom,rfl⟩
  · rename_i notAtom
    split at decoded
    · rename_i cell
      have same := Option.some.inj decoded
      subst pointer
      have packed := Nat.mod_add_div (word-32768) 4
      have exactWord : 32768+4*((word-32768)/4) = word := by omega
      refine ⟨?_,exactWord⟩
      change 32768+4*((word-32768)/4) < 4294967296
      rw [exactWord]
      exact cell.1
    · cases decoded

/-- Each atom-region field is an unsigned halfword, even though the machine
    represents the loaded value in an i32. No whole-heap window is needed. -/
theorem decoded_halfword_width {word : Nat} {pointer : Ptr}
    (halfword : word < 65536) (decoded : decodePointer word = some pointer) :
    match pointer with
    | .atom symbol => symbol < 32768
    | .cell index => index < 8192 := by
  obtain ⟨encoded,same⟩ := decoded_word_identity decoded
  cases pointer with
  | atom symbol => exact encoded
  | cell index =>
    change 32768+4*index = word at same
    omega

end SectorLisp.WasmBridge.RepairedReader

#print axioms SectorLisp.WasmBridge.RepairedReader.decoded_word_identity
#print axioms SectorLisp.WasmBridge.RepairedReader.decoded_halfword_width
