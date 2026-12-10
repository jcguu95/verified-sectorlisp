import SectorLisp.X86.InternSemantics
import SectorLisp.X86.InternFoundProcedure
import SectorLisp.X86.InternNewNameProcedure

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Append resources apply only when a name is absent. Finding an existing
name does not require spare append space or a next-empty byte. -/
structure InternAppendResources (semantic : AssemblyLisp.EvalState) (before : State)
    (scratch finish : Nat) (token : List Byte) : Prop where
  sourceEnd : scratch+token.length+1 < 65536
  destinationEnd : finish+token.length+1 < 32768
  codeSeparate : 471 ≤ finish
  tokenSeparate : finish+token.length+1 ≤ scratch
  stackSeparate : finish+token.length+1 < (before.regs .sp).toNat-2
  fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < finish
  empty : before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0

/-- The full actual Intern return is represented against a semantic result
computed before execution, including old-name first match versus new append. -/
structure InternProcedurePost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch finish : Nat) (token : List Byte) (records : List (Nat × List Byte)) : Prop where
  representation : EvalMemoryRep (internPreparedState semantic before) out
  code : RuntimeCodeLoaded out
  result : out.regs .ax = encodePtr (.atom (internName token records finish).symbol)
  resultBound : (internName token records finish).symbol < 32768
  restored : out.regs .cx = before.regs .cx
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 (internName token records finish).records (internName token records finish).finish
  firstMatch : firstInitialName token (internName token records finish).records = some (internName token records finish).symbol
  registers : ∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di → reg ≠ .bp →
    out.regs reg = before.regs reg
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- Both actual189 branches refine the same ordered internName function.
The input lookup chooses the proof branch and derives a finite budget before
all actual architectural traces; no successful CPU state or machine IH is
assumed. Full heap/atomic/BP/token/table/caller frames are retained. COPY
resources are conditional on absence, and BIOS events are proved empty for
this procedure. GetToken/general READ and full evaluator closure are separate. -/
theorem intern_procedure_execution {semantic : AssemblyLisp.EvalState} {st : State}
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
    (world : BiosWorld) :
    ∃ (steps : Nat) (out : State), ArchitectureCore.Steps steps st out ∧ BiosExecution steps st out world world [] ∧
      InternProcedurePost semantic st out scratch finish token records ∧
      (∀ actual, ArchitectureCore.Steps steps st actual → BiosExecution steps st actual world world [] ∧
        InternProcedurePost semantic st actual scratch finish token records) := by
  cases lookup : firstInitialName token records with
  | none =>
    have resources := appendResources lookup
    obtain ⟨searchSteps,out,run,bios,post,allActual⟩ := intern_new_name_procedure_execution rep tokenRep scanRep lookup
      nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper tokenSeparate
      resources.sourceEnd resources.destinationEnd resources.codeSeparate resources.tokenSeparate resources.stackSeparate
      resources.fields resources.empty world
    have liftPost : ∀ out : State, InternNewNameProcedurePost semantic st out scratch finish token records →
        InternProcedurePost semantic st out scratch finish token records := by
      intro out result
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_new lookup] using result.resultWord
      · simpa only [intern_name_new lookup] using result.resultBound
      · simpa only [intern_name_new lookup] using result.scanRep
    exact ⟨8+searchSteps,out,run,bios,liftPost out post,fun actual observed =>
      ⟨(allActual actual observed).1,liftPost actual (allActual actual observed).2⟩⟩
  | some symbol =>
    have esDs : st.segments .es = st.segments .ds := es.trans rep.heap.ds.symm
    obtain ⟨searchSteps,out,run,bios,post,allActual⟩ := intern_found_procedure_execution rep tokenRep scanRep lookup
      scratchStart scratchFinish countBound code entry esDs forward zero cs ss lower upper atomicBelow tokenSeparate tableSeparate world
    have liftPost : ∀ out : State, InternFoundProcedurePost semantic st out scratch symbol token records finish →
        InternProcedurePost semantic st out scratch finish token records := by
      intro out result
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_existing lookup] using result.resultWord
      · simpa only [intern_name_existing lookup] using result.resultBound
      · simpa only [intern_name_existing lookup] using result.scanRep
    exact ⟨5+searchSteps,out,run,bios,liftPost out post,fun actual observed =>
      ⟨(allActual actual observed).1,liftPost actual (allActual actual observed).2⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_procedure_execution
