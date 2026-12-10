import SectorLisp.X86.GetTokenProcedureScanBackward
import SectorLisp.X86.GetTokenScanFinish
import SectorLisp.X86.TokenScanTailSemantics

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Caller-visible inverse from real GetToken86, with an actual first-stop
scan and the observed decoded three-instruction return suffix. The computed
finite scanner determines token/queue/cache. Original BH0 is transported by
BX preservation; RET returns through the original caller RAM word. No token
result, desired caller IP or successful interpreter post is assumed. -/
theorem get_token_procedure_backward {semantic : AssemblyLisp.EvalState} {before stopped out : State}
    {world after : BiosWorld} {finish count : Nat} {records : List (Nat × List Byte)} {events : List BiosEvent}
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
    (suffix : ArchitectureCore.Steps 3 stopped out) :
    ∃ result, ArchitectureCore.Steps (count+3) before out ∧
      BiosExecution (count+3) before out world after events ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic before stopped out after (32768+4*semantic.data.next) records finish result ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨result,observed,post⟩ := get_token_procedure_scan_backward assumptions rep scan code entry room forward cs es ss
    lower upper fields tableSeparate run
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [post.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact zero
  have resources := post.ready
  have returned := get_token_return_execution resources.representation resources.prefix resources.destination stoppedZero
    resources.code post.entry resources.cs resources.ss resources.heapSeparate resources.upper after
  have same : out=getTokenReturn stopped := (returned.2.2.2 out suffix).1
  have finished := get_token_scan_finish_execution post stoppedZero
  have fullPost : GetTokenScanReturnPost semantic before stopped out after (32768+4*semantic.data.next) records finish result := by
    rw [same]
    exact finished.2.2
  have suffixBios : BiosExecution 3 stopped out after after [] := (returned.2.2.2 out suffix).2.1
  have fullRun : BiosExecution (count+3) before out world after events := by
    simpa only [List.append_nil] using bios_execution_append (bios_until_raw run) suffixBios
  exact ⟨result,bios_execution_steps fullRun,fullRun,observed,fullPost,
    scan_token_nonempty observed,scan_token_last_key observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_backward
