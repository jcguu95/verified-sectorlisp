import SectorLisp.X86.GetTokenProcedureFirstStopForward
import SectorLisp.X86.GetTokenProcedureBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Semantic success from an empty token at actual86 is equivalent to an
actual finite first-stop scan followed by the observed three-instruction
return. Machine existence contains no chosen token or output post. Finite
BIOS supply and preservation-only ABI are explicit environment conditions. -/
theorem get_token_procedure_success_iff_execution {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {finish : Nat} {records : List (Nat × List Byte)}
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    : (∃ result, scanToken (readByteReg before .dl) [] world.keys=some result) ↔
      (∃ count stopped out after events,
        BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events ∧
        ArchitectureCore.Steps 3 stopped out) := by
  constructor
  · rintro ⟨result,observed⟩
    obtain ⟨count,stopped,after,events,run,suffix,steps,bios,post,nonempty,lastKey⟩ :=
      get_token_procedure_first_stop_forward supply rep scan code entry room forward cs es ss lower upper fields tableSeparate zero observed
    exact ⟨count,stopped,getTokenReturn stopped,after,events,run,suffix⟩
  · rintro ⟨count,stopped,out,after,events,run,suffix⟩
    obtain ⟨result,steps,bios,observed,post,nonempty,lastKey⟩ :=
      get_token_procedure_backward assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run suffix
    exact ⟨result,observed⟩

/-- Any admitted actual86 first-stop scan and actual return suffix has the
complete caller token/cache/memory post of the computed semantic result.
This does not select the existence witness constructed by the forward proof. -/
theorem get_token_procedure_every_execution_correct {semantic : AssemblyLisp.EvalState} {before stopped out : State}
    {world after : BiosWorld} {finish count : Nat} {records : List (Nat × List Byte)} {events : List BiosEvent} {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffix : ArchitectureCore.Steps 3 stopped out) :
    GetTokenScanReturnPost semantic before stopped out after (32768+4*semantic.data.next) records finish result := by
  obtain ⟨actual,steps,bios,computed,post,nonempty,lastKey⟩ :=
    get_token_procedure_backward assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run suffix
  have same : actual=result := Option.some.inj (computed.symm.trans observed)
  cases same
  exact post

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_success_iff_execution
#print axioms SectorLisp.X86.get_token_procedure_every_execution_correct
