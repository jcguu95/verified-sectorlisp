import SectorLisp.X86.InternReaderSpareBytes
import SectorLisp.X86.BiosExecutionFirstStop
import SectorLisp.X86.InternReaderReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Initial represented Intern inputs construct one finite actual execution.
Its first caller return is extracted and checked by the full spare inverse,
so the computed-name post and remaining RAM interval refer to that same run. -/
theorem intern_reader_spare_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {world : BiosWorld} {scratch finish limit : Nat} {token : List Byte} {records : List (Nat × List Byte)}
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
    (appendResources : firstInitialName token records=none → InternAppendResources semantic st scratch finish token) :
    ∃ (count : Nat) (out : State), BiosExecutionUntil (internCallerBoundary st) count st out world world [] ∧
      ArchitectureCore.Steps count st out ∧ BiosExecution count st out world world [] ∧
      InternProcedurePost semantic st out scratch finish token records ∧
      ReaderSpareBytes out (internName token records finish).finish limit := by
  obtain ⟨fullCount,fullOut,fullSteps,fullBios,fullPost,allActual⟩ := intern_procedure_execution rep tokenRep scanRep
    nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow
    tokenSeparate tableSeparate appendResources world
  obtain ⟨count,out,after,events,bounded,run,steps,bios⟩ :=
    bios_execution_first_stop_exists (halt := internCallerBoundary st) fullBios fullPost.stack
  obtain ⟨post,worldSame,eventSame,preserved⟩ := intern_reader_spare_caller_return spare separate within
    rep tokenRep scanRep nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper
    atomicBelow tokenSeparate tableSeparate appendResources run
  rw [←worldSame,eventSame] at run bios
  exact ⟨count,out,run,steps,bios,post,preserved⟩

/-- Unified reader resources and an initial spare interval supply Intern's
arithmetic and next-empty resources. Initial code/atomic separation and source
room remain explicit facts. The constructed actual189 first return has the
computed reader state/common post and retains the spare suffix for later reads. -/
theorem intern_reader_spare_resource_execution {reader : AssemblyReader.ReaderState}
    {st : State} {world : BiosWorld} {token : List Byte} {budget limit : Nat}
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0) :
    ∃ (count : Nat) (out : State), BiosExecutionUntil (internCallerBoundary st) count st out world world [] ∧
      ArchitectureCore.Steps count st out ∧ BiosExecution count st out world world [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) st out world
        (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit := by
  have localRoom : 16≤budget := allowance
  have room := resources.stackRoom
  have names := AssemblyReader.reader_name_frame_intern reader token
  have table := resources.table
  have initialTable : reader.finish<(st.regs .sp).toNat-2 := by have monotone := names.1; omega
  have atomicBelow : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := resources.fields symbol car cdr defined
    omega
  have start : (st.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [rep.evaluation.heap.frontier,encodeCell_toNat rep.evaluation.heap.capacity]
    rfl
  have countBound : token.length+1<65536 := by omega
  have appendResources : firstInitialName token reader.records=none →
      InternAppendResources reader.eval st (32768+4*reader.eval.data.next) reader.finish token := by
    intro missing
    have appendWithin : reader.finish+token.length+1≤limit := by simpa only [intern_name_new missing] using within
    exact reader_append_resources_of_budget missing resources allowance sourceRoom
      (reader_append_memory_of_spare spare appendWithin codeSeparate fieldsFrontier)
  obtain ⟨count,out,run,steps,bios,post,preserved⟩ := intern_reader_spare_execution (world := world) spare separate within
    rep.evaluation tokenRep rep.symbols nonempty start destination countBound code entry es forward zero cs ss
    (by omega) resources.stackUpper atomicBelow (Or.inr (by have upper := resources.stackUpper; omega))
    initialTable appendResources
  exact ⟨count,out,run,steps,bios,intern_reader_post rep start destination countBound post,preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_reader_spare_execution
#print axioms SectorLisp.X86.intern_reader_spare_resource_execution
