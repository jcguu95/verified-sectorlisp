import SectorLisp.X86.GetTokenProcedureLowerFrame
import SectorLisp.X86.GetTokenProcedureScanBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Arbitrary admitted complete GetToken86 execution preserves every boot
byte below its complete save interval, including unused future symbol bytes.
The final BH0 is derived from the actual BX frame, and the actual suffix is
used rather than replaced by a chosen return. No semantic token result or
final-zero resource appears in the premises. -/
theorem get_token_procedure_return_lower_frame {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped out)
    {point : Address} (protection : TokenLowerProtected before point) :
    out.memory point=before.memory point := by
  obtain ⟨result,observed,post⟩ := get_token_procedure_scan_backward assumptions rep scan code entry room forward
    cs es ss lower upper fields tableSeparate run
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [post.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact zero
  have protectedStopped : TokenLowerProtected stopped point := by
    unfold TokenLowerProtected
    rw [post.stack]
    exact protection
  have tail := get_token_return_lower_frame post.ready post.entry stoppedZero suffixRun after protectedStopped
  have scanByte := get_token_procedure_scan_lower_frame assumptions rep scan code entry room forward
    cs es ss lower upper fields tableSeparate run protection
  exact tail.trans scanByte

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_return_lower_frame
