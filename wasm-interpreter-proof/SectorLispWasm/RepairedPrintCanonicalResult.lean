import SectorLispWasm.RepairedPrintResultWidth

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Each accepted raw AX word has a canonical typed pointer without imposing
an upper bound on the whole Wasm heap. Heap liveness remains a separate duty. -/
theorem print_word_canonical (word : X86.Word)
    (accepted : word.toNat<32768 ∨ word.toNat%4=0) :
    ∃ result, PrintResultFits result ∧ X86.encodePtr result=word := by
  by_cases atom : word.toNat<32768
  · refine ⟨.atom word.toNat,atom,?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [X86.encodePtr,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt word.isLt
  · have aligned : word.toNat%4=0 := accepted.resolve_left atom
    refine ⟨.cell ((word.toNat-32768)/4),?_,?_⟩
    · change (word.toNat-32768)/4<8192
      have range:=word.isLt
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [X86.encodePtr,X86.encodeCell,BitVec.toNat_ofNat]
      have range:=word.isLt
      omega

/-- Original AX encoding is injective on canonical results. This removes the
large-heap alias ambiguity; an arbitrary PtrInHeap premise alone does not. -/
theorem print_result_unique {first second : Ptr}
    (firstFits : PrintResultFits first) (secondFits : PrintResultFits second)
    (same : X86.encodePtr first=X86.encodePtr second) : first=second := by
  have word:=congrArg BitVec.toNat same
  cases first <;> cases second <;>
    simp only [PrintResultFits] at firstFits secondFits <;>
    simp only [X86.encodePtr,X86.encodeCell,BitVec.toNat_ofNat] at word
  · congr 1;omega
  · omega
  · omega
  · congr 1;omega

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.print_word_canonical
#print axioms SectorLisp.WasmBridge.RepairedReader.print_result_unique
