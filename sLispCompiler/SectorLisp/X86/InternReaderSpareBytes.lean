import SectorLisp.X86.ReaderCallSpareBytes
import SectorLisp.X86.InternProcedureCallerReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual PUSH CX and four memory-free preparation instructions retain the
original spare interval for either permitted auxiliary-flag choice. -/
theorem intern_preparation_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit) (auxiliary : Bool)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-2) :
    ReaderSpareBytes (internPreparation4 auxiliary (internSave st)) frontier limit := by
  have saved : ReaderSpareBytes (internSave st) frontier limit :=
    reader_push_spare_bytes spare .cx ds cs ss lower upper separate
  exact ⟨saved.ordered,saved.bounded,saved.bytes⟩

/-- The same arbitrary actual Intern189 first-return run derives the full
computed-name post and preserves the spare suffix after its computed frontier.
Existing-name traversal has no memory writes after PUSH; missing-name traversal
is cut at its actual REP219 state, followed by actual COPY/POP/RET. Neither
final spare RAM nor a successful machine return post is an input premise. -/
theorem intern_reader_spare_caller_return {count : Nat} {semantic : AssemblyLisp.EvalState}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish limit : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (spare : ReaderSpareBytes st finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token records finish).finish≤limit)
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (nonempty : token≠[])
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded st) (entry : st.ip=189)
    (es : st.segments .es=0x7c0) (forward : st.flags.direction=false)
    (zero : readByteReg st .bh=0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (appendResources : firstInitialName token records=none → InternAppendResources semantic st scratch finish token)
    (run : BiosExecutionUntil (internCallerBoundary st) count st out world after events) :
    InternProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] ∧
      ReaderSpareBytes out (internName token records finish).finish limit := by
  obtain ⟨post,worldSame,eventSame⟩ := intern_procedure_caller_return rep tokenRep scanRep nonempty
    scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow
    tokenSeparate tableSeparate appendResources run
  obtain ⟨auxiliary,remaining,entryCost,entryPrefix,tail,preparedPost⟩ := intern_entry_caller_prefix rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate run
  let prepared := internPreparation4 auxiliary (internSave st)
  have preparedSpare : ReaderSpareBytes prepared finish limit :=
    intern_preparation_spare_bytes spare auxiliary rep.heap.ds cs ss lower upper separate
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  have preparedForward : prepared.flags.direction=false := preparedPost.direction.trans forward
  have preserved : ReaderSpareBytes out (internName token records finish).finish limit := by
    cases lookup : firstInitialName token records with
    | some symbol =>
      obtain ⟨matched,ignoredWorld,ignoredEvents⟩ := intern_ordered_search_caller_return preparedPost.tokenRep
        preparedPost.scanRep lookup preparedPost.saved preparedPost.counter countBound preparedEs preparedForward
        preparedPost.code preparedZero preparedPost.stack (intern_search_frame_refl prepared)
        preparedPost.entry preparedPost.destination tail
      rw [intern_name_existing lookup]
      refine ⟨preparedSpare.ordered,preparedSpare.bounded,?_⟩
      intro offset above below
      rw [matched.memory,matched.segments]
      exact preparedSpare.bytes offset above below
    | none =>
      have resources := appendResources lookup
      have appendedWithin : finish+token.length+1≤limit := by simpa only [intern_name_new lookup] using within
      obtain ⟨searchCount,copyState,copyRemaining,searchCost,searchPrefix,copyTail,copyEntry⟩ :=
        intern_missing_copy_caller_prefix preparedPost.tokenRep preparedPost.scanRep lookup preparedPost.saved
          preparedPost.counter countBound preparedEs preparedForward preparedPost.code preparedZero preparedPost.stack
          (intern_search_frame_refl prepared) preparedPost.entry preparedPost.destination tail
      have copySp : copyState.regs .sp=prepared.regs .sp :=
        copyEntry.frame.registers .sp (by decide) (by decide) (by decide) (by decide)
      have copyStack : copyState.regs .sp=st.regs .sp-2 := copySp.trans preparedPost.stack
      have copySpNat : (copyState.regs .sp).toNat=(st.regs .sp).toNat-2 := by
        rw [copyStack]
        exact word_decrement_toNat _ 2 (by omega)
      have copyDs : copyState.segments .ds=0x7c0 :=
        (congrFun copyEntry.frame.segments .ds).trans ((congrFun preparedPost.segments .ds).trans rep.heap.ds)
      have copyEs : copyState.segments .es=0x7c0 :=
        (congrFun copyEntry.frame.segments .es).trans ((congrFun preparedPost.segments .es).trans es)
      have copySs : copyState.segments .ss=0x7c0 :=
        (congrFun copyEntry.frame.segments .ss).trans ((congrFun preparedPost.segments .ss).trans ss)
      have copyCs : copyState.segments .cs=0x7c0 :=
        (congrFun copyEntry.frame.segments .cs).trans ((congrFun preparedPost.segments .cs).trans cs)
      have copyForward : copyState.flags.direction=false := copyEntry.frame.direction.trans preparedForward
      have copySpare : ReaderSpareBytes copyState finish limit := by
        refine ⟨preparedSpare.ordered,preparedSpare.bounded,?_⟩
        intro offset above below
        rw [copyEntry.frame.memory,copyEntry.frame.segments]
        exact preparedSpare.bytes offset above below
      have copiedSpare := intern_copy_spare_bytes copySpare appendedWithin copyEntry.source copyEntry.destination
        copyEntry.counter copyForward copyDs copyEs resources.sourceEnd
      obtain ⟨copyCount,outCode,copyPost,ignoredWorld,ignoredEvents⟩ := intern_copy_caller_return
        copyEntry.source copyEntry.destination copyEntry.counter copyForward copyDs copyEs copySs copyCs
        resources.sourceEnd resources.destinationEnd resources.codeSeparate
        (by rw [copySpNat]; have bound := resources.stackSeparate; omega)
        (by rw [copySpNat]; omega) (intern_search_code preparedPost.code copyEntry.frame)
        copyEntry.entry copyStack copyTail
      rw [intern_name_new lookup]
      refine ⟨copiedSpare.ordered,copiedSpare.bounded,?_⟩
      intro offset above below
      rw [copyPost.memory,copyPost.segments]
      have copiedSegments : (internCopy copyState).segments=copyState.segments := (intern_copy_data_frame copyState).2.1
      simpa only [copiedSegments] using copiedSpare.bytes offset above below
  exact ⟨post,worldSame,eventSame,preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_preparation_spare_bytes
#print axioms SectorLisp.X86.intern_reader_spare_caller_return
