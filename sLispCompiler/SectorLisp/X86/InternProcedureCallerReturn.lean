import SectorLisp.X86.InternProcedure
import SectorLisp.X86.InternFoundCallerReturn
import SectorLisp.X86.InternNewNameCallerReturn

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Any actual finite first-caller-return execution of Intern189 refines the
initially computed ordered internName result. Both existing and appended
symbols retain the complete Lisp heap, atomic fields, prepared cache, token,
table and caller frame. Only initial resource bounds and BIOS environment
are premises; neither a selected instruction budget nor a successful final
machine state is assumed. -/
theorem intern_procedure_caller_return {count : Nat} {semantic : AssemblyLisp.EvalState}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (nonempty : token ≠ [])
    (scratchStart : (st.regs .cx).toNat = scratch) (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (countBound : token.length+1 < 65536) (code : RuntimeCodeLoaded st) (entry : st.ip = 189)
    (es : st.segments .es = 0x7c0) (forward : st.flags.direction = false)
    (zero : readByteReg st .bh = 0) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < (st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch)
    (tableSeparate : finish < (st.regs .sp).toNat-2)
    (appendResources : firstInitialName token records = none → InternAppendResources semantic st scratch finish token)
    (run : BiosExecutionUntil (internCallerBoundary st) count st out world after events) :
    InternProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] := by
  cases lookup : firstInitialName token records with
  | none =>
    have resources := appendResources lookup
    obtain ⟨result,worldSame,eventSame⟩ := intern_new_name_caller_return rep tokenRep scanRep lookup
      nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper tokenSeparate
      resources.sourceEnd resources.destinationEnd resources.codeSeparate resources.tokenSeparate resources.stackSeparate
      resources.fields resources.empty run
    have post : InternProcedurePost semantic st out scratch finish token records := by
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_new lookup] using result.resultWord
      · simpa only [intern_name_new lookup] using result.resultBound
      · simpa only [intern_name_new lookup] using result.scanRep
    exact ⟨post,worldSame,eventSame⟩
  | some symbol =>
    obtain ⟨result,worldSame,eventSame⟩ := intern_found_caller_return rep tokenRep scanRep lookup
      scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow tokenSeparate tableSeparate run
    have post : InternProcedurePost semantic st out scratch finish token records := by
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_existing lookup] using result.resultWord
      · simpa only [intern_name_existing lookup] using result.resultBound
      · simpa only [intern_name_existing lookup] using result.scanRep
    exact ⟨post,worldSame,eventSame⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_procedure_caller_return
