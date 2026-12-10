import SectorLisp.X86.TokenScanControl

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A successful scan has a nonempty token, retains the normalized ASCII
of its final processed key as pending lookahead, and caches exactly the last
consumed original key. CR normalization does not replace that cached key. -/
theorem scan_token_tail_properties {pending : Byte} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending token keys=some result) :
    0<result.token.length ∧ result.pending=normalizeEchoByte result.cache.ascii ∧
      keys[result.consumed-1]?=some result.cache := by
  induction keys generalizing pending token result with
  | nil => simp [scanToken] at observed
  | cons key rest ih =>
    by_cases keepScanning : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88
    · rw [scan_token_more pending token key rest keepScanning] at observed
      cases tail : scanToken (normalizeEchoByte key.ascii) (appendTokenByte pending token) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by simpa [tail] using observed
        cases same
        have facts := ih tail
        have consumed := scan_token_consumed tail
        refine ⟨facts.1,facts.2.1,?_⟩
        change (key::rest)[(next.consumed+1)-1]?=some next.cache
        rw [show (next.consumed+1)-1=next.consumed by omega]
        have index : next.consumed=(next.consumed-1)+1 := by omega
        rw [index]
        change rest[next.consumed-1]?=some next.cache
        exact facts.2.2
    · rw [scan_token_stop pending token key rest keepScanning] at observed
      have same := Option.some.inj observed
      cases same
      have notSpace : ¬pending.toNat≤32 := by
        intro space
        have target : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88 := by
          simp only [tokenDecisionTarget,if_pos space]
        exact keepScanning target
      refine ⟨?_,rfl,rfl⟩
      change 0<(appendTokenByte pending token).length
      simp only [appendTokenByte,if_neg notSpace,List.length_append,List.length_singleton]
      omega

theorem scan_token_nonempty {pending : Byte} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending token keys=some result) : 0<result.token.length :=
  (scan_token_tail_properties observed).1

theorem scan_token_last_key {pending : Byte} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending token keys=some result) : keys[result.consumed-1]?=some result.cache :=
  (scan_token_tail_properties observed).2.2

end SectorLisp.X86

#print axioms SectorLisp.X86.scan_token_tail_properties
#print axioms SectorLisp.X86.scan_token_nonempty
#print axioms SectorLisp.X86.scan_token_last_key
