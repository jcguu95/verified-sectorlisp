import SectorLisp.X86.GetListScanEvents
import SectorLisp.X86.GetListCallerTokenBranch
import SectorLisp.X86.GetListEmptySegmentedBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The empty-list machine post and actual semantic/machine event agreement
retain all heap, partial atomic fields, symbols, cache, pending and BIOS world.
The closing branch changes no allocated cell or ordered name-table record. -/
theorem assembly_reader_empty_return_rep {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent} {result : TokenScanResult}
    (initial : AssemblyReaderRep reader before world)
    (semantic : AssemblyReader.ReadList context reader
      (AssemblyReader.scanState context reader result) (.atom 0) events)
    (machine : BiosExecution count before out world after events)
    (post : GetListEmptyPost reader.eval before out after reader.records reader.finish result) :
    AssemblyReaderRep (AssemblyReader.scanState context reader result) out after := by
  have replay : observeBiosEvents world events=
      some (AssemblyReader.scanState context reader result).eval.world := by
    rw [← initial.environment]
    exact AssemblyReader.read_list_world_observed semantic
  have worldSame : after=(AssemblyReader.scanState context reader result).eval.world :=
    Option.some.inj ((bios_execution_observed machine).symm.trans replay)
  exact ⟨⟨post.representation.heap,post.representation.atomic,post.representation.cache⟩,
    post.symbols,post.pending,worldSame.symm⟩

/-- ONE arbitrary whole GetList288 first-caller-return computes the scanner
result. Its closing branch derives an exact pure ReadList NIL derivation,
complete reader state, real NIL word, full original-caller post and exact I/O.
The scanner/return/dispatch/NIL segments all come from that same whole run;
non-closing executions remain admitted for the recursive cons proof. -/
theorem get_list_empty_reader_backward {reader : AssemblyReader.ReaderState}
    {before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      (result.token=[41] →
        AssemblyReader.ReadList (tokenReaderContext before) reader
          (AssemblyReader.scanState (tokenReaderContext before) reader result) (.atom 0) events ∧
        AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) out after ∧
        out.regs .ax=encodePtr (.atom 0) ∧
        GetListEmptyPost reader.eval before out after reader.records reader.finish result ∧
        events=AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_list_caller_token_branch assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [← rep.pending,rep.environment]
    exact observed
  refine ⟨result,semanticObserved,?_⟩
  intro closing
  have nilEntry : middle.ip=371 := by simpa only [if_pos closing] using branch.entry
  obtain ⟨computed,computedScan,computedClosing,nilCountEqual,steps,bios,post,tailEmpty⟩ :=
    get_list_empty_segmented_backward assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero scanRun suffixSteps dispatchSteps nilEntry callerTail
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  have countSame : count=scanCount+7 := by omega
  have eventSame : events=scanEvents := by rw [eventOrder,tailEmpty,List.append_nil]
  rw [← countSame,← eventSame] at bios
  obtain ⟨eventResult,eventObserved,trace⟩ := get_list_scan_events assumptions rep.evaluation rep.symbols
    code entry room forward cs es ss lower upper fields tableSeparate zero scanRun
  have eventResultSame : eventResult=result := Option.some.inj (eventObserved.symm.trans observed)
  subst eventResult
  have semanticTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    rw [eventSame]
    simpa only [AssemblyReader.scanEvents,rep.environment] using trace
  have semanticRun : AssemblyReader.ReadList (tokenReaderContext before) reader
      (AssemblyReader.scanState (tokenReaderContext before) reader result) (.atom 0) events := by
    rw [semanticTrace]
    exact AssemblyReader.ReadList.nil (context := tokenReaderContext before) (st := reader)
      (result := result) semanticObserved closing
  have represented := assembly_reader_empty_return_rep rep semanticRun bios post
  exact ⟨semanticRun,represented,post.resultWord,post,semanticTrace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.assembly_reader_empty_return_rep
#print axioms SectorLisp.X86.get_list_empty_reader_backward
