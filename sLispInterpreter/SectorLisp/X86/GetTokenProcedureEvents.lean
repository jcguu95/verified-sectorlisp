import SectorLisp.X86.TokenScanEvents
import SectorLisp.X86.GetTokenProcedureBackward
import SectorLisp.X86.GetTokenProcedureFirstStopForward
import SectorLisp.X86.AssemblyReaderRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Extend the exact event theorem to actual GetToken86. The first MOV is
inverted from the same run and derives the empty-prefix loop invariant from
initial resources. It preserves DL and BX, so no new event context is chosen. -/
theorem get_token_procedure_scan_events {semantic : AssemblyLisp.EvalState}
    {before stopped : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      events=(world.keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) := by
  obtain ⟨remaining,countEqual,tail,enteredCode,pre⟩ :=
    get_token_until_enter code entry (bios_until_stopped run) run
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  obtain ⟨result,observed,trace⟩ := get_token_scan_events_backward assumptions ready rfl pre.entry tail
  have dx := pre.registers .dx (by decide)
  have bx := pre.registers .bx (by decide)
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,dx]
  have contextSame : tokenReaderContext (getTokenEnter before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,bx]
  rw [pending] at observed
  rw [contextSame] at trace
  exact ⟨result,observed,trace⟩

/-- Initial86 scan plus its observed real three-instruction suffix refines
the pure computed scanState with complete RAM/table/lookahead/world and exact
I/O events. No intermediate successful machine post or semantic result is
assumed; both are obtained from the same execution. -/
theorem get_token_procedure_reader_backward {reader : AssemblyReader.ReaderState}
    {before stopped out : State} {world after : BiosWorld} {count : Nat}
    {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffix : ArchitectureCore.Steps 3 stopped out) :
    ∃ result : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      ArchitectureCore.Steps (count+3) before out ∧
      BiosExecution (count+3) before out world after events ∧
      GetTokenScanReturnPost reader.eval before stopped out after (32768+4*reader.eval.data.next)
        reader.records reader.finish result ∧
      AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) out after ∧
      events=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      0<result.token.length := by
  obtain ⟨result,steps,bios,observed,post,nonempty,lastKey⟩ :=
    get_token_procedure_backward assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run suffix
  obtain ⟨computed,computedScan,trace⟩ := get_token_procedure_scan_events assumptions rep.evaluation rep.symbols
    code entry room forward cs es ss lower upper fields tableSeparate run
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [← rep.pending,rep.environment]
    exact observed
  have semanticTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    simpa only [AssemblyReader.scanEvents,rep.environment] using trace
  have represented := assembly_reader_scan_return_rep rep semanticObserved post bios semanticTrace
  exact ⟨result,semanticObserved,steps,bios,post,represented,semanticTrace,nonempty⟩

/-- Computed scanner success and finite independent firmware supply construct
an actual initial86 scan/return with the same complete reader representation
and I/O trace. Preservation assumptions are used to verify that constructed
trace too; they contain no desired token, world or interpreter return state. -/
theorem get_token_procedure_reader_forward {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) :
    ∃ (count : Nat) (stopped out : State) (after : BiosWorld) (events : List BiosEvent),
      BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events ∧
      ArchitectureCore.Steps 3 stopped out ∧
      ArchitectureCore.Steps (count+3) before out ∧
      BiosExecution (count+3) before out world after events ∧
      AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) out after ∧
      events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,← rep.environment]
    exact observed
  obtain ⟨count,stopped,after,events,run,suffix,steps,bios,post,nonempty,lastKey⟩ :=
    get_token_procedure_first_stop_forward supply rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero machineObserved
  obtain ⟨computed,computedScan,actualSteps,actualBios,actualPost,represented,trace,actualNonempty⟩ :=
    get_token_procedure_reader_backward assumptions rep code entry room forward cs es ss lower upper
      fields tableSeparate zero run suffix
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  exact ⟨count,stopped,getTokenReturn stopped,after,events,run,suffix,actualSteps,actualBios,represented,trace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_scan_events
#print axioms SectorLisp.X86.get_token_procedure_reader_backward
#print axioms SectorLisp.X86.get_token_procedure_reader_forward
