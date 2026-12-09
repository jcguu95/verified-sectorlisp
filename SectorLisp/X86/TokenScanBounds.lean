import SectorLisp.X86.TokenScanSemantics

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Each iteration appends either zero or one byte, before consuming a key. -/
theorem append_token_byte_length (pending : Byte) (token : List Byte) :
    token.length≤(appendTokenByte pending token).length ∧
    (appendTokenByte pending token).length≤token.length+1 := by
  by_cases space : pending.toNat≤32
  · simp only [appendTokenByte,if_pos space]
    constructor <;> omega
  · simp only [appendTokenByte,if_neg space,List.length_append,List.length_singleton]
    constructor <;> omega

/-- Every successful finite scan grows the accumulated token by at most
one byte for each actually consumed key. This derives scratch capacity from
an input budget, rather than assuming room separately at every iteration. -/
theorem scan_token_length {pending : Byte} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending token keys=some result) :
    token.length≤result.token.length ∧ result.token.length≤token.length+result.consumed := by
  induction keys generalizing pending token result with
  | nil => simp [scanToken] at observed
  | cons key rest ih =>
    have appended := append_token_byte_length pending token
    by_cases keepScanning : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88
    · rw [scan_token_more pending token key rest keepScanning] at observed
      cases tail : scanToken (normalizeEchoByte key.ascii) (appendTokenByte pending token) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by simpa [tail] using observed
        cases same
        have bounded := ih tail
        change token.length≤next.token.length ∧ next.token.length≤token.length+(next.consumed+1)
        constructor <;> omega
    · rw [scan_token_stop pending token key rest keepScanning] at observed
      have same := Option.some.inj observed
      cases same
      exact appended

/-- A whole-queue capacity bound implies the final token and its required
terminator fit below the16-bit offset limit. No wrapping scratch allocation
is used to justify a successful scan. -/
theorem scan_token_scratch_bound {pending : Byte} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    {scratch : Nat} (room : scratch+token.length+keys.length+1<65536)
    (observed : scanToken pending token keys=some result) : scratch+result.token.length+1<65536 := by
  have lengthBound := scan_token_length observed
  have consumed := scan_token_consumed observed
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.append_token_byte_length
#print axioms SectorLisp.X86.scan_token_length
#print axioms SectorLisp.X86.scan_token_scratch_bound
