import SectorLisp.X86.TokenScanTailSemantics

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The binary treats every byte33 through41 as a one-byte delimiter;
its actual comparison is not restricted to the two parenthesis bytes. -/
def TokenLexeme (token : List Byte) : Prop :=
  (∃ byte, token=[byte] ∧ 32<byte.toNat ∧ byte.toNat≤41) ∨
    (0<token.length ∧ ∀ byte∈token, 41<byte.toNat)

/-- A scanner continuation accumulates only name bytes. A pending space
or delimiter can occur only before any name byte was accumulated. These
hypotheses describe an intermediate scanner state, not a successful run. -/
theorem scan_token_lexeme {pending : Byte} {token : List Byte}
    {keys : List BiosKey} {result : TokenScanResult}
    (nameBytes : ∀ byte∈token, 41<byte.toNat)
    (shortPending : pending.toNat≤41 → token=[])
    (observed : scanToken pending token keys=some result) :
    TokenLexeme result.token := by
  induction keys generalizing pending token result with
  | nil => simp [scanToken] at observed
  | cons key rest ih =>
    by_cases keepScanning : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88
    · rw [scan_token_more pending token key rest keepScanning] at observed
      cases tail : scanToken (normalizeEchoByte key.ascii) (appendTokenByte pending token) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by
          simpa [tail] using observed
        cases same
        have appendedNames : ∀ byte∈appendTokenByte pending token, 41<byte.toNat := by
          by_cases space : pending.toNat≤32
          · simpa only [appendTokenByte,if_pos space] using nameBytes
          · have oldName : 41<pending.toNat := by
              by_cases short : pending.toNat≤41
              · have stop : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=118 := by
                  simp only [tokenDecisionTarget,if_neg space,if_pos short]
                exact False.elim ((by decide : (118 : Word)≠88) (stop.symm.trans keepScanning))
              · omega
            intro byte member
            simp only [appendTokenByte,if_neg space,List.mem_append,List.mem_singleton] at member
            rcases member with old | sameByte
            · exact nameBytes byte old
            · subst byte
              exact oldName
        have appendedShort : (normalizeEchoByte key.ascii).toNat≤41 →
            appendTokenByte pending token=[] := by
          intro nextShort
          by_cases space : pending.toNat≤32
          · rw [appendTokenByte,if_pos space]
            exact shortPending (by omega)
          · by_cases oldShort : pending.toNat≤41
            · have stop : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=118 := by
                simp only [tokenDecisionTarget,if_neg space,if_pos oldShort]
              exact False.elim ((by decide : (118 : Word)≠88) (stop.symm.trans keepScanning))
            · have noMore : ¬41<(normalizeEchoByte key.ascii).toNat := by omega
              have stop : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=118 := by
                simp only [tokenDecisionTarget,if_neg space,if_neg oldShort,if_neg noMore]
              exact False.elim ((by decide : (118 : Word)≠88) (stop.symm.trans keepScanning))
        exact ih (result := next) appendedNames appendedShort tail
    · rw [scan_token_stop pending token key rest keepScanning] at observed
      have same := Option.some.inj observed
      cases same
      have notSpace : ¬pending.toNat≤32 := by
        intro space
        have loop : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88 := by
          simp only [tokenDecisionTarget,if_pos space]
        exact keepScanning loop
      change TokenLexeme (appendTokenByte pending token)
      rw [appendTokenByte,if_neg notSpace]
      by_cases short : pending.toNat≤41
      · apply Or.inl
        exact ⟨pending,by simpa only [shortPending short,List.nil_append],by omega,short⟩
      · apply Or.inr
        refine ⟨by simp only [List.length_append,List.length_singleton]; omega,?_⟩
        intro byte member
        simp only [List.mem_append,List.mem_singleton] at member
        rcases member with old | sameByte
        · exact nameBytes byte old
        · subst byte
          omega

/-- Empty-entry scanning needs no character-class restriction on either
pending lookahead or queued keys. The shape follows from real comparisons. -/
theorem scan_token_empty_lexeme {pending : Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending [] keys=some result) : TokenLexeme result.token := by
  exact scan_token_lexeme (by simp) (fun _ => rfl) observed

/-- A left-parenthesis byte anywhere in a generated empty-entry token
forces that entire token to be the single-byte left-parenthesis token. -/
theorem scan_token_left_parenthesis {pending : Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending [] keys=some result) :
    (40 : Byte)∈result.token ↔ result.token=[40] := by
  constructor
  · intro member
    rcases scan_token_empty_lexeme observed with ⟨byte,single,_,_⟩ | ⟨_,names⟩
    · rw [single] at member
      have same : (40 : Byte)=byte := by simpa only [List.mem_singleton] using member
      simpa only [←same] using single
    · have impossible := names (40 : Byte) member
      change 41<40 at impossible
      omega
  · intro single
    simp only [single,List.mem_singleton]

end SectorLisp.X86

#print axioms SectorLisp.X86.scan_token_lexeme
#print axioms SectorLisp.X86.scan_token_empty_lexeme
#print axioms SectorLisp.X86.scan_token_left_parenthesis
