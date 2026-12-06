import SectorLisp.X86.GetObjectFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem get_object_atom_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

/-- Complete atomic GetObject185: actual CMP/JE dispatch plus full Intern189
existing-name/new-name execution. The finite common count is derived from
input RAM/name-table semantics before all admitted traces, with no successful
GetToken state, CPU output or recursive machine hypothesis. The caller, heap,
atomic/cache/frontier, ordered table and token contract is rooted at185.
GetToken input/BIOS reachability, list reader and general READ remain open. -/
theorem get_object_atom_procedure_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (nonempty : token ≠ [])
    (scratchStart : (st.regs .cx).toNat = scratch) (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (countBound : token.length+1 < 65536) (code : RuntimeCodeLoaded st) (entry : st.ip = 185)
    (notOpening : readByteReg st .al ≠ BitVec.ofNat 8 40)
    (es : st.segments .es = 0x7c0) (forward : st.flags.direction = false)
    (zero : readByteReg st .bh = 0) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < (st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch)
    (tableSeparate : finish < (st.regs .sp).toNat-2)
    (appendResources : firstInitialName token records = none → InternAppendResources semantic st scratch finish token)
    (world : BiosWorld) :
    ∃ (internSteps : Nat) (out : State), ArchitectureCore.Steps (2+internSteps) st out ∧
      BiosExecution (2+internSteps) st out world world [] ∧
      InternProcedurePost semantic st out scratch finish token records ∧
      (∀ actual, ArchitectureCore.Steps (2+internSteps) st actual →
        BiosExecution (2+internSteps) st actual world world [] ∧
        InternProcedurePost semantic st actual scratch finish token records) := by
  have dispatch := get_object_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have internEntry : (getObjectDispatch st).ip=189 := by
    rw [frame.entry,if_neg notOpening]
  have actualRep := get_object_dispatch_eval_memory rep frame
  have actualToken := get_object_token_rep tokenRep frame
  have actualScan := get_object_symbol_scan scanRep frame
  have actualZero : readByteReg (getObjectDispatch st) .bh=0 := by
    simpa only [readByteReg,frame.registers] using zero
  obtain ⟨internSteps,out,internRun,internBios,post,allIntern⟩ := intern_procedure_execution actualRep actualToken actualScan nonempty
    (by simpa only [frame.registers] using scratchStart) (by simpa only [frame.registers] using scratchFinish)
    countBound dispatch.2.2.1 internEntry (by simpa only [frame.segments] using es) (frame.direction.trans forward)
    actualZero (by simpa only [frame.segments] using cs) (by simpa only [frame.segments] using ss)
    (by simpa only [frame.registers] using lower) (by simpa only [frame.registers] using upper)
    (by simpa only [frame.registers] using atomicBelow) (by simpa only [frame.registers] using tokenSeparate)
    (by simpa only [frame.registers] using tableSeparate)
    (fun missing => get_object_append_resources (appendResources missing) frame) world
  have bios : BiosExecution (2+internSteps) st out world world [] := by
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 internBios
  refine ⟨internSteps,out,bios_execution_steps bios,bios,get_object_intern_post frame post,?_⟩
  intro actual observed
  obtain ⟨actualEntry,observedDispatch,observedIntern⟩ := get_object_atom_split (n := 2) (m := internSteps) observed
  have same := get_object_dispatch_actual_exact code entry observedDispatch
  subst actualEntry
  obtain ⟨actualBios,actualPost⟩ := allIntern actual observedIntern
  exact ⟨by simpa only [List.nil_append] using bios_execution_append dispatch.2.1 actualBios,
    get_object_intern_post frame actualPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_atom_procedure_execution
