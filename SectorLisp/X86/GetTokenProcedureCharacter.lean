import SectorLisp.X86.TokenScanSavedCharacter
import SectorLisp.X86.GetTokenEnterUntil
import SectorLisp.X86.GetTokenEntryResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- The caller-visible last-character and left-parenthesis classification
from the actual86 entry. The empty loop invariant and pending DL are derived
from the real initial MOV DI,CX on the same observed first-stop execution.
No first-character or saved-SI condition is supplied by the caller or BIOS. -/
theorem get_token_procedure_character {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent} {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (returned : GetTokenScanReturnPost semantic before stopped out after
      (32768+4*semantic.data.next) records finish result) :
    (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) := by
  obtain ⟨remaining,countEqual,tail,loaded,pre⟩ :=
    get_token_until_enter code entry (bios_until_stopped run) run
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [pre.registers .dx (by decide)]
  obtain ⟨computed,computedScan,saved,nonspace⟩ :=
    get_token_scan_saved_character assumptions ready rfl pre.entry tail
  have originalScan : scanToken (readByteReg before .dl) [] world.keys=some computed := by
    rw [←pending]
    exact computedScan
  have same : computed=result := Option.some.inj (originalScan.symm.trans observed)
  cases same
  have callerSaved := get_token_return_saved_character returned saved
  exact ⟨callerSaved,get_token_reader_left_parenthesis observed callerSaved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_character
