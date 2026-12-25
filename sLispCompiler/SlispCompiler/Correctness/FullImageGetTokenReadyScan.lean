import SectorLisp.X86.TokenScanSemantics
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- The existing source scanner at the actual already-appended label21 boundary.
Aided by Muse Spark and Codex. -/
/-- Same finite source algorithm, shifted after the initial pending-byte append.
The remaining key list decreases; exhausted input supplies no return. -/
def scanTokenReady (pending : Byte) (token : List Byte) : List BiosKey → Option TokenScanResult
  | [] => none
  | key::rest =>
    let next := normalizeEchoByte key.ascii
    if tokenDecisionTarget pending next=88 then
      (scanTokenReady next (appendTokenByte next token) rest).map
        (fun result => {result with consumed := result.consumed+1})
    else some ⟨token,next,key,rest,1⟩

/-- The shifted boundary retains the COMPLETE original source scan result. -/
theorem scanTokenReady_source (pending : Byte) (token : List Byte) (keys : List BiosKey) :
    scanTokenReady pending (appendTokenByte pending token) keys = scanToken pending token keys := by
  induction keys generalizing pending token with
  | nil => rfl
  | cons key rest ih =>
    by_cases loop : tokenDecisionTarget pending (normalizeEchoByte key.ascii)=88
    · simp only [scanTokenReady,scanToken,loop,ite_true,ih]
    · simp only [scanTokenReady,scanToken,loop,ite_false]

/-- The original source decision matches every actual relocated loop arm. -/
theorem tokenDecision_loop_iff (old new : Byte) : tokenDecisionTarget old new=88 ↔
    old.toNat≤32 ∨ (41<old.toNat ∧ 41<new.toNat) := by
  by_cases space : old.toNat≤32
  · simp [tokenDecisionTarget,space]
  · by_cases delimiter : old.toNat≤41
    · simp [tokenDecisionTarget,space,delimiter];omega
    · by_cases above : 41<new.toNat
      · simp [tokenDecisionTarget,space,delimiter,above];omega
      · simp [tokenDecisionTarget,space,delimiter,above]

/-- Actual terminal condition is the complement of the source loop decision. -/
theorem tokenDecision_terminal_iff (old new : Byte) : tokenDecisionTarget old new≠88 ↔
    32<old.toNat ∧ (old.toNat≤41 ∨ new.toNat≤41) := by
  change ¬(tokenDecisionTarget old new=88) ↔ _
  rw [tokenDecision_loop_iff];omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.scanTokenReady_source
#print axioms SlispCompiler.Correctness.tokenDecision_loop_iff
#print axioms SlispCompiler.Correctness.tokenDecision_terminal_iff
