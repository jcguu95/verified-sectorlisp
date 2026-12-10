import SectorLisp.X86.GetTokenProcedureEvents
import SectorLisp.X86.GetObjectTokenEntryResources
import SectorLisp.X86.GetObjectTokenUntilCall

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual READ182→first118 segment computes its complete scanner events.
CALL is inverted from this same trace, and its derived resource/frame package
supplies actual86. The initial BX/DL context survives CALL. No output token,
chosen echo sequence or successful intermediate interpreter post is supplied. -/
theorem get_object_scan_events {semantic : AssemblyLisp.EvalState}
    {before stopped : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      events=(world.keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) := by
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper
    fields tableSeparate zero world
  obtain ⟨remaining,countEqual,tail⟩ :=
    get_object_token_until_call code entry (bios_until_stopped run) run
  obtain ⟨result,observed,trace⟩ := get_token_procedure_scan_events assumptions
    prepared.representation prepared.symbols prepared.code prepared.entry room prepared.forward
    prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate tail
  rw [prepared.pending] at observed
  have registers := get_object_token_call_registers before
  have bx := registers.2.1 .bx (by decide)
  have contextSame : tokenReaderContext (getObjectTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,bx]
  rw [contextSame] at trace
  exact ⟨result,observed,trace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_scan_events
