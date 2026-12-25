import SectorLispWasm.RepairedPrintCanonicalSource

namespace SectorLisp.WasmBridge.RepairedReader

/-- The actual typed interpretation of a returned raw AX word. Only words
admitted by the original pointer encoding are proved to round-trip; unaligned
raw cell words and failure semantics are not silently validated. -/
def decodePrintWord (word : X86.Word) : Ptr :=
  if word.toNat < 32768 then .atom word.toNat else .cell ((word.toNat-32768)/4)

/-- Decoding a 16-bit result gives the existing canonical PRINT result width,
without a bound on the whole heap. Encoding/liveness require their own proof. -/
theorem decode_print_word_fits (word : X86.Word) : PrintResultFits (decodePrintWord word) := by
  unfold decodePrintWord
  split
  · assumption
  · change (word.toNat-32768)/4 < 8192
    have range := word.isLt
    omega

private theorem decode_print_word_encode {pointer : Ptr} (fits : PrintResultFits pointer) :
    decodePrintWord (X86.encodePtr pointer)=pointer := by
  cases pointer with
  | atom symbol =>
    change symbol < 32768 at fits
    simp only [X86.encodePtr,decodePrintWord,BitVec.toNat_ofNat]
    have modulus : symbol % 65536 = symbol := Nat.mod_eq_of_lt (by omega)
    rw [modulus,if_pos fits]
  | cell index =>
    change index < 8192 at fits
    simp only [X86.encodePtr,X86.encodeCell,decodePrintWord,BitVec.toNat_ofNat]
    have modulus : (32768+4*index)%65536=32768+4*index := Nat.mod_eq_of_lt (by omega)
    rw [modulus,if_neg (by omega)]
    congr 1
    omega

/-- Decode any valid original AX alias to the unique canonical live pointer.
The exact AX word and same heap are retained; different aliases are not equated. -/
theorem decode_print_pointer {next : Nat} {pointer : Ptr}
    (valid : X86.PtrInHeap next pointer) :
    PrintResultFits (decodePrintWord (X86.encodePtr pointer)) ∧
      X86.PtrInHeap next (decodePrintWord (X86.encodePtr pointer)) ∧
      X86.encodePtr (decodePrintWord (X86.encodePtr pointer))=X86.encodePtr pointer := by
  obtain ⟨canonical,fits,live,same⟩ := print_pointer_canonical valid
  have decoded : decodePrintWord (X86.encodePtr pointer)=canonical := by
    rw [←same]
    exact decode_print_word_encode fits
  rw [decoded]
  exact ⟨fits,live,same⟩

/-- The raw-word decoder gives an exact admitted original PRINT source result
with the same recursive execution, cost, state and events. Result-width and
post-state/machine-run premises are unnecessary. -/
theorem print_builtin_word_decode {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st out : AssemblyLisp.EvalState} {arguments first environment pointer : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names st arguments first environment out pointer events cost) :
    PrintBuiltinCost context names st arguments first environment out
      (decodePrintWord (X86.encodePtr pointer)) events cost ∧
      PrintResultFits (decodePrintWord (X86.encodePtr pointer)) := by
  obtain ⟨registers,requests,execution,returned,valid,state,eventEq⟩ := source
  obtain ⟨fits,live,same⟩ := decode_print_pointer valid
  exact ⟨⟨registers,requests,execution,returned.trans same.symm,live,state,eventEq⟩,fits⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.decode_print_word_fits
#print axioms SectorLisp.WasmBridge.RepairedReader.decode_print_pointer
#print axioms SectorLisp.WasmBridge.RepairedReader.print_builtin_word_decode
