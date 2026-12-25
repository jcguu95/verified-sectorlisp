import SectorLisp.X86.ReaderStrictObjectPrefix
import SectorLisp.X86.ReaderCallerReturnBoundary
import SectorLisp.X86.GetListCallerTokenBranch
import SectorLisp.X86.GetListEmptyForward
import SectorLisp.X86.ReaderReturnPost
import SectorLisp.X86.GetTokenReaderSpareBytes
import SectorLisp.X86.ReaderCallSpareBytes

namespace SectorLisp.X86

theorem get_list_boundary_loop_entry {halt : State → Prop} {semantic : AssemblyLisp.EvalState} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {finish count : Nat}
    {records : List (Nat × List Byte)}
    (boundary : ReaderCallerBoundary before halt)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118 ∨ halt state) count before out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (fun state => state.ip=118 ∨ halt state) 2 before
        (getTokenEnter (getListTokenCall before)) world world [] ∧
      BiosExecutionUntil (fun state => state.ip=118 ∨ halt state) remaining
        (getTokenEnter (getListTokenCall before)) out world after events ∧
      TokenLoopReady semantic (getTokenEnter (getListTokenCall before))
        (32768+4*semantic.data.next) [] records finish world.keys.length ∧
      (getTokenEnter (getListTokenCall before)).regs .sp=before.regs .sp-2 ∧
      ¬((getTokenEnter (getListTokenCall before)).ip=118 ∨ halt (getTokenEnter (getListTokenCall before))) := by
  have beforeActive : ¬(before.ip=118 ∨ halt before) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (288 : Word)≠118) (entry.symm.trans ip)
    · exact reader_caller_boundary_same_active boundary rfl caller
  obtain ⟨calledRemaining,callCost,callPrefix,callTail⟩ := get_list_caller_until_call code entry beforeActive run
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have calledStack : (getListTokenCall before).regs .sp=before.regs .sp-2 := (get_list_token_call_registers before).1
  have calledActive : ¬((getListTokenCall before).ip=118 ∨ halt (getListTokenCall before)) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (86 : Word)≠118) (prepared.entry.symm.trans ip)
    · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) calledStack caller
  obtain ⟨remaining,enterCost,enterPrefix,enterTail,enterPost⟩ :=
    get_token_caller_until_enter prepared.code prepared.entry calledActive callTail
  have ready := get_token_enter_ready prepared.representation prepared.symbols prepared.code enterPost room
    prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate
  have enteredStack : (getTokenEnter (getListTokenCall before)).regs .sp=before.regs .sp-2 :=
    (enterPost.registers .sp (by decide)).trans calledStack
  have enteredActive : ¬((getTokenEnter (getListTokenCall before)).ip=118 ∨ halt (getTokenEnter (getListTokenCall before))) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (88 : Word)≠118) (enterPost.entry.symm.trans ip)
    · exact reader_caller_boundary_saved_active (offset := 2) boundary (by omega) enteredStack caller
  have combined : BiosExecutionPrefix (fun state => state.ip=118 ∨ halt state) 2 before
      (getTokenEnter (getListTokenCall before)) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append callPrefix enterPrefix
  exact ⟨remaining,by omega,combined,enterTail,ready,enteredStack,enteredActive⟩


theorem get_list_boundary_scan_segment {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+remaining ∧ events=scanEvents++tailEvents ∧ stopped.ip=118 ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      BiosExecutionPrefix halt scanCount before stopped world next scanEvents ∧
      BiosExecutionUntil halt remaining stopped out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result := by
  have endpoint : out.ip=118 ∨ halt out := Or.inr (bios_until_stopped run)
  obtain ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,cost,eventOrder,markerRun,guarded,last⟩ :=
    bios_until_first_cut (cut := fun state : State => state.ip=118 ∨ halt state) run endpoint
  obtain ⟨loopCount,entryCost,entryPrefix,loopRun,ready,loopStack,loopActive⟩ :=
    get_list_boundary_loop_entry boundary rep scan code entry room forward cs es ss lower upper fields tableSeparate zero markerRun
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have entered := (get_token_enter_execution prepared.code prepared.entry world).2.2.2.1
  obtain ⟨result,observed,post,loop118,loopCallerActive⟩ :=
    get_token_boundary_scan_until boundary (by omega) assumptions ready rfl entered.entry loopStack loopRun
  have pending : readByteReg (getTokenEnter (getListTokenCall before)) .dl=readByteReg before .dl := by
    have enteredPending : readByteReg (getTokenEnter (getListTokenCall before)) .dl=
        readByteReg (getListTokenCall before) .dl := by
      simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [entered.registers .dx (by decide)]
    exact enteredPending.trans prepared.pending
  have originalObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [←pending]
    exact observed
  have first118 : BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents :=
    bios_until_retarget markerRun (fun state hit => Or.inl hit) post.entry
  exact ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,result,cost,eventOrder,post.entry,first118,
    guarded,last,originalObserved⟩


theorem get_list_boundary_token_return {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped returned : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+3+remaining ∧ events=scanEvents++tailEvents ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      ArchitectureCore.Steps 3 stopped returned ∧
      BiosExecutionPrefix halt (scanCount+3) before returned world next scanEvents ∧
      BiosExecutionUntil halt remaining returned out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getListTokenCall before) stopped returned next
        (32768+4*semantic.data.next) records finish result ∧
      returned.ip=291 ∧ returned.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=41 ↔ result.token=[41]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨scanCount,suffixCount,stopped,next,scanEvents,tailEvents,firstResult,
      cost,eventOrder,stoppedEntry,scanRun,scanPrefix,callerTail,firstObserved⟩ :=
    get_list_boundary_scan_segment boundary assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  obtain ⟨calledCount,callCost,calledTail⟩ := get_list_token_until_call code entry stoppedEntry scanRun
  have prepared := get_list_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  obtain ⟨scanResult,calledObserved,scanPost⟩ := get_token_procedure_scan_backward assumptions
    prepared.representation prepared.symbols prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss
    prepared.lower prepared.upper prepared.fields prepared.tableSeparate calledTail
  have ready := scanPost.ready
  have stoppedStack : stopped.regs .sp=before.regs .sp-2 :=
    scanPost.stack.trans (get_list_token_call_registers before).1
  have stoppedZero : readByteReg stopped .bh=0 := by
    have bx := scanPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [bx]
    exact prepared.zero
  obtain ⟨remaining,returnCost,returnPrefix,tail,suffixSteps,returnPost,returnStack,returnActive⟩ :=
    get_token_boundary_until_return boundary (by omega) ready.representation ready.«prefix» ready.destination stoppedZero ready.code scanPost.entry
      ready.cs ready.ss ready.heapSeparate ready.upper stoppedStack callerTail
  obtain ⟨result,fullSteps,fullBios,observed,post,returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_list_token_backward assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero
      scanRun suffixSteps
  have fullPrefix : BiosExecutionPrefix halt (scanCount+3) before
      (getTokenReturn stopped) world next scanEvents := by
    simpa only [List.append_nil] using bios_prefix_append scanPrefix returnPrefix
  exact ⟨scanCount,remaining,stopped,getTokenReturn stopped,next,scanEvents,tailEvents,result,
    by omega,eventOrder,scanRun,suffixSteps,fullPrefix,tail,observed,post,
    returnedEntry,returnedStack,classification,nonempty,lastKey⟩


theorem get_list_boundary_token_branch {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped returned middle : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+5+remaining ∧ events=scanEvents++tailEvents ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      ArchitectureCore.Steps 3 stopped returned ∧ ArchitectureCore.Steps 2 returned middle ∧
      BiosExecutionPrefix halt (scanCount+5) before middle world next scanEvents ∧
      BiosExecutionUntil halt remaining middle out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getListTokenCall before) stopped returned next
        (32768+4*semantic.data.next) records finish result ∧
      GetListTokenBranchPost semantic returned middle (32768+4*semantic.data.next) records finish result ∧
      returned.ip=291 ∧ returned.regs .sp=before.regs .sp ∧ middle.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=41 ↔ result.token=[41]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨scanCount,dispatchCount,stopped,returned,next,scanEvents,tailEvents,result,
      tokenCost,eventOrder,scanRun,suffixSteps,tokenPrefix,callerTail,observed,post,
      returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_list_boundary_token_return boundary assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  have returnedActive := reader_caller_boundary_same_active boundary returnedStack
  have compareActive := reader_caller_boundary_same_active boundary
    (show (getListCompare returned).regs .sp=before.regs .sp from returnedStack)
  obtain ⟨remaining,dispatchCost,dispatchPrefix,tail,dispatchSteps,dispatchCode,dispatchPost⟩ :=
    get_list_until_dispatch post.code returnedEntry returnedActive compareActive callerTail
  have middleStack : (getListDispatch returned).regs .sp=before.regs .sp :=
    (congrFun dispatchPost.registers .sp).trans returnedStack
  have branch := get_list_token_dispatch_post post classification dispatchPost dispatchCode
  have fullPrefix : BiosExecutionPrefix halt (scanCount+5) before
      (getListDispatch returned) world next scanEvents := by
    simpa only [Nat.add_assoc,List.append_nil] using bios_prefix_append tokenPrefix dispatchPrefix
  exact ⟨scanCount,remaining,stopped,returned,getListDispatch returned,next,scanEvents,tailEvents,result,
    by omega,eventOrder,scanRun,suffixSteps,dispatchSteps,fullPrefix,tail,observed,post,branch,
    returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩


/-- Closing NIL from the same unrestricted caller trace, including actual
scanner scratch preservation and readonly branch/NIL frames. The operational
boundary is independent of machine completion; the computed token is fixed
by the original pure scan. Recursive list correctness is not an input. -/
theorem get_list_nil_boundary_reader_backward {halt : State → Prop}
    {reader : AssemblyReader.ReaderState} {before out : State} {world after : BiosWorld}
    {count limit : Nat} {events : List BiosEvent} {expected : TokenScanResult}
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (spare : ReaderSpareBytes before reader.finish limit) (separate : limit<(before.regs .sp).toNat-10)
    (expectedScan : scanToken reader.pending [] reader.eval.world.keys=some expected)
    (closing : expected.token=[41])
    (run : BiosExecutionUntil halt count before out world after events) :
    AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader expected) out after ∧
    GetListEmptyPost reader.eval before out after reader.records reader.finish expected ∧
    ReaderSpareBytes out reader.finish limit ∧
    events=AssemblyReader.scanEvents (tokenReaderContext before) reader expected := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_list_boundary_token_branch boundary assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [←rep.pending,rep.environment]
    exact observed
  have same : result=expected := Option.some.inj (semanticObserved.symm.trans expectedScan)
  subst result
  have nilEntry : middle.ip=371 := by simpa only [if_pos closing] using branch.entry
  obtain ⟨nilCost,worldSame,tailEmpty,auxiliary,outSame,nilPost⟩ :=
    get_list_nil_boundary_return boundary branch.representation branch.code nilEntry middleStack callerTail
  subst after
  have post := get_list_empty_post tokenPost branch nilPost entry ss lower upper returnedStack
  obtain ⟨eventResult,eventObserved,trace⟩ := get_list_scan_events assumptions rep.evaluation rep.symbols
    code entry room forward cs es ss lower upper fields tableSeparate zero scanRun
  have eventResultSame : eventResult=expected := Option.some.inj (eventObserved.symm.trans observed)
  subst eventResult
  have semanticTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader expected := by
    rw [eventOrder,tailEmpty,List.append_nil]
    simpa only [AssemblyReader.scanEvents,rep.environment] using trace
  have semanticRun : AssemblyReader.ReadList (tokenReaderContext before) reader
      (AssemblyReader.scanState (tokenReaderContext before) reader expected) (.atom 0) events := by
    rw [semanticTrace]
    exact AssemblyReader.ReadList.nil expectedScan closing
  have represented := assembly_reader_empty_return_rep rep semanticRun (bios_until_raw run) post
  have prepared := get_list_token_entry_resources rep.evaluation rep.symbols code entry forward cs es ss
    lower upper fields tableSeparate zero world
  obtain ⟨scanRemaining,scanCost,scanTail⟩ := get_list_token_until_call code entry (bios_until_stopped scanRun) scanRun
  have calledRep : AssemblyReaderRep reader (getListTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans rep.pending,rep.environment⟩
  have calledSpare : ReaderSpareBytes (getListTokenCall before) reader.finish limit :=
    get_list_token_call_spare_bytes spare rep.evaluation.heap.ds cs ss (by omega) upper (by omega)
  obtain ⟨computed,computedScan,scanCpu,scanBios,scanPost,scanRep,scanTrace,scanNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare (by rw [prepared.stackNat]; omega) assumptions calledRep
      prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixSteps
  have middleSpare : ReaderSpareBytes middle reader.finish limit := by
    refine ⟨returnedSpare.ordered,returnedSpare.bounded,?_⟩
    intro offset above below
    rw [branch.frame.memory,branch.frame.segments]
    exact returnedSpare.bytes offset above below
  have finalSpare : ReaderSpareBytes out reader.finish limit := by
    refine ⟨middleSpare.ordered,middleSpare.bounded,?_⟩
    intro offset above below
    rw [nilPost.frame.memory,nilPost.frame.segments]
    exact middleSpare.bytes offset above below
  exact ⟨represented,post,finalSpare,semanticTrace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_boundary_loop_entry
#print axioms SectorLisp.X86.get_list_boundary_scan_segment
#print axioms SectorLisp.X86.get_list_boundary_token_return
#print axioms SectorLisp.X86.get_list_boundary_token_branch
#print axioms SectorLisp.X86.get_list_nil_boundary_reader_backward
