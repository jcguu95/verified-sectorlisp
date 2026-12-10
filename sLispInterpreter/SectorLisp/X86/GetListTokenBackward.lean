import SectorLisp.X86.GetListTokenUntilCall
import SectorLisp.X86.GetListTokenEntryResources
import SectorLisp.X86.GetTokenProcedureBackward
import SectorLisp.X86.TokenScanDelimiter

namespace SectorLisp.X86
set_option autoImplicit false

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Arbitrary actual GetList288→first118 execution plus its observed return
suffix computes the token and caller AL classification. The CALL is extracted
from that same run, and the scanner result is an output. No finite firmware
supply, selected token, successful interpreter run or post is assumed. -/
theorem get_list_token_backward {semantic : AssemblyLisp.EvalState}
    {before stopped returned : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped returned) :
    ∃ result, ArchitectureCore.Steps (count+3) before returned ∧
      BiosExecution (count+3) before returned world after events ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getListTokenCall before) stopped returned after
        (32768+4*semantic.data.next) records finish result ∧
      returned.ip=291 ∧ returned.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=41 ↔ result.token=[41]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨remaining,countEqual,tail⟩ := get_list_token_until_call code entry (bios_until_stopped run) run
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss lower upper
    fields tableSeparate zero world
  obtain ⟨result,steps,bios,observed,post,nonempty,lastKey⟩ := get_token_procedure_backward assumptions
    prepared.representation prepared.symbols prepared.code prepared.entry room prepared.forward prepared.cs prepared.es
    prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate prepared.zero tail suffixRun
  have originalScan : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [←prepared.pending]
    exact observed
  have fullRun : BiosExecution (count+3) before returned world after events := by
    have combined := bios_execution_append prepared.bios bios
    simpa only [countEqual,Nat.add_assoc,List.nil_append] using combined
  have classification := get_token_procedure_right_parenthesis assumptions prepared.representation prepared.symbols prepared.code
    prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate tail observed post
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stack : returned.regs .sp=before.regs .sp := by
    rw [post.stack,(get_list_token_call_registers before).1]
    exact stackCancel
  exact ⟨result,bios_execution_steps fullRun,fullRun,originalScan,post,post.returned.trans prepared.caller,
    stack,classification,nonempty,lastKey⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_token_backward
