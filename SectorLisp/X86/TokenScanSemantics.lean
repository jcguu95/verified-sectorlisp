import SectorLisp.X86.TokenByteDecision
import SectorLisp.X86.GetTokenEchoPost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A repeat iteration appends the current pending byte only when nonspace.
The next processed key is consumed after this append, as in actual88→98. -/
def appendTokenByte (pending : Byte) (accumulated : List Byte) : List Byte :=
  if pending.toNat≤32 then accumulated else accumulated++[pending]

structure TokenScanResult where
  token : List Byte
  pending : Byte
  cache : BiosKey
  remaining : List BiosKey
  consumed : Nat
  deriving DecidableEq, Repr

/-- Finite input scanner matching actual append/read/echo/decision order.
The original key word is cached; only its lookahead ASCII is CR-normalized.
An exhausted queue supplies no terminating read. No output token is an input
or chosen oracle, and recursion decreases the actual remaining key list. -/
def scanToken (pending : Byte) (accumulated : List Byte) : List BiosKey → Option TokenScanResult
  | [] => none
  | key::rest =>
    let next := normalizeEchoByte key.ascii
    let appended := appendTokenByte pending accumulated
    if tokenDecisionTarget pending next=88 then
      (scanToken next appended rest).map (fun result => {result with consumed := result.consumed+1})
    else some ⟨appended,next,key,rest,1⟩

theorem scan_token_stop (pending : Byte) (accumulated : List Byte) (key : BiosKey) (rest : List BiosKey)
    (stop : tokenDecisionTarget pending (normalizeEchoByte key.ascii) ≠ 88) :
    scanToken pending accumulated (key::rest)=some ⟨appendTokenByte pending accumulated,normalizeEchoByte key.ascii,key,rest,1⟩ := by
  simp only [scanToken,if_neg stop]

theorem scan_token_more (pending : Byte) (accumulated : List Byte) (key : BiosKey) (rest : List BiosKey)
    (keepScanning : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88) :
    scanToken pending accumulated (key::rest)=
      (scanToken (normalizeEchoByte key.ascii) (appendTokenByte pending accumulated) rest).map
        (fun result => {result with consumed := result.consumed+1}) := by
  simp only [scanToken,if_pos keepScanning]

/-- The semantic scanner consumes a positive bounded prefix and returns the
actual suffix of the input queue. This supplies a finite induction measure. -/
theorem scan_token_consumed {pending : Byte} {accumulated : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (observed : scanToken pending accumulated keys=some result) :
    1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed := by
  induction keys generalizing pending accumulated result with
  | nil => simp [scanToken] at observed
  | cons key rest ih =>
    by_cases keepScanning : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88
    · rw [scan_token_more pending accumulated key rest keepScanning] at observed
      cases tail : scanToken (normalizeEchoByte key.ascii) (appendTokenByte pending accumulated) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by simpa [tail] using observed
        cases same
        have bounded := ih tail
        refine ⟨by change 1≤next.consumed+1; omega,
          by change next.consumed+1≤(key::rest).length; simp only [List.length_cons]; omega,?_⟩
        change next.remaining=rest.drop next.consumed
        exact bounded.2.2
    · rw [scan_token_stop pending accumulated key rest keepScanning] at observed
      have same := Option.some.inj observed
      cases same
      exact ⟨by change 1≤1; decide,by simp,by simp⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.scan_token_stop
#print axioms SectorLisp.X86.scan_token_more
#print axioms SectorLisp.X86.scan_token_consumed
