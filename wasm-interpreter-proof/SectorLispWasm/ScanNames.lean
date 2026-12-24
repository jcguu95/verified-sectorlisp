import SectorLispWasm.EqTokenSpelling

namespace SectorLisp.WasmBridge
open Wasm

/-- Index-based name validity is equivalent to nonzero membership. -/
theorem no_nul_iff (bytes : List X86.Byte) : NoNul bytes ↔ ∀ byte, byte ∈ bytes → byte ≠ 0 := by
  constructor
  · intro nonzero byte member
    obtain ⟨i,bound,equal⟩ := List.mem_iff_getElem.mp member
    rw [←equal]; exact nonzero i bound
  · intro nonzero i bound
    exact nonzero bytes[i] (List.getElem_mem bound)

/-- Only the real nonspace append branch adds a byte, and that byte cannot be NUL. -/
theorem no_nul_append_token (pending : X86.Byte) (token : List X86.Byte) (nonzero : NoNul token) :
    NoNul (X86.appendTokenByte pending token) := by
  rw [no_nul_iff] at nonzero ⊢
  by_cases space : pending.toNat ≤ 32
  · simpa only [X86.appendTokenByte,space,ite_true] using nonzero
  · have pendingNonzero : pending ≠ 0 := by intro zero; simp [zero] at space
    simp only [X86.appendTokenByte,space,ite_false,List.mem_append,List.mem_singleton]
    intro byte member
    rcases member with old | equal
    · exact nonzero byte old
    · simpa only [equal] using pendingNonzero

/-- Every successful source scanner result has no embedded NUL when the accumulated token has none.
This discharges intern's token-validity premise for ordinary READ scanning from []. -/
theorem scan_token_no_nul (pending : X86.Byte) (token : List X86.Byte) (keys : List X86.BiosKey)
    (result : X86.TokenScanResult) (nonzero : NoNul token)
    (observed : X86.scanToken pending token keys = some result) : NoNul result.token := by
  induction keys generalizing pending token result with
  | nil => simp [X86.scanToken] at observed
  | cons key rest ih =>
    have appended := no_nul_append_token pending token nonzero
    by_cases more : X86.tokenDecisionTarget pending (X86.normalizeEchoByte key.ascii) = 88
    · rw [X86.scan_token_more pending token key rest more] at observed
      cases tail : X86.scanToken (X86.normalizeEchoByte key.ascii) (X86.appendTokenByte pending token) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by simpa [tail] using observed
        cases same
        exact ih (X86.normalizeEchoByte key.ascii) (X86.appendTokenByte pending token) next appended tail
    · rw [X86.scan_token_stop pending token key rest more] at observed
      have same := Option.some.inj observed
      cases same
      exact appended

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.no_nul_iff

#print axioms SectorLisp.WasmBridge.no_nul_append_token

#print axioms SectorLisp.WasmBridge.scan_token_no_nul
