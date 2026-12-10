import SectorLisp.X86.InternMissingReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem intern_new_loop_split {n m : Nat} {st out : State}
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

/-- Finite actual missing-name search197 followed by real REP/POPCX/RET.
The common budget is derived before all admitted loop states/AF choices;
existence and every trace carry the same full new-name semantic result,
heap/atomic/cache/table/token/caller post. Initial PUSH/preparation is separate. -/
theorem intern_new_name_loop_uniform {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (missing : firstInitialName token records = none)
    (nonempty : token ≠ []) (scratchWord : before.regs .cx = BitVec.ofNat 16 scratch)
    (saved : loadWord before .ss (before.regs .sp) = BitVec.ofNat 16 scratch)
    (count : before.regs .bp = BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1 < 65536)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs = 0x7c0)
    (ss : before.segments .ss = 0x7c0) (es : before.segments .es = 0x7c0)
    (forward : before.flags.direction = false) (zero : readByteReg before .bh = 0)
    (sourceEnd : scratch+token.length+1 < 65536) (destinationEnd : finish+token.length+1 < 32768)
    (codeSeparate : 471 ≤ finish) (tokenSeparate : finish+token.length+1 ≤ scratch)
    (stackSeparate : finish+token.length+1 ≤ (before.regs .sp).toNat)
    (stackBound : (before.regs .sp).toNat+3 < 32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < finish)
    (empty : before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0)
    (world : BiosWorld) :
    ∃ searchSteps : Nat, ∀ current : State, InternSearchFrame before current → current.ip = 197 → current.regs .di = 0 →
      ∃ out : State, ArchitectureCore.Steps (searchSteps+3) current out ∧
        BiosExecution (searchSteps+3) current out world world [] ∧
        InternNewNamePost semantic before out scratch finish token records ∧
        (∀ actual, ArchitectureCore.Steps (searchSteps+3) current actual →
          BiosExecution (searchSteps+3) current actual world world [] ∧
          InternNewNamePost semantic before actual scratch finish token records) := by
  have esDs : before.segments .es = before.segments .ds := es.trans rep.heap.ds.symm
  obtain ⟨searchSteps,searchMachine⟩ := intern_missing_search_uniform tokenRep scanRep missing saved count countBound
    esDs forward code zero world
  refine ⟨searchSteps,?_⟩
  intro current frame entry destination
  obtain ⟨copyState,searchRun,searchBios,copyEntry,allSearch⟩ := searchMachine current frame entry destination
  have returnMachine := intern_missing_copy_return_execution rep tokenRep scanRep missing nonempty scratchWord
    copyEntry code cs ss es forward sourceEnd destinationEnd codeSeparate tokenSeparate stackSeparate stackBound fields empty world
  obtain ⟨out,returnRun,returnBios,post,allReturn⟩ := returnMachine
  have fullBios : BiosExecution (searchSteps+3) current out world world [] := by
    simpa only [List.nil_append] using bios_execution_append searchBios returnBios
  refine ⟨out,bios_execution_steps fullBios,fullBios,post,?_⟩
  intro actual observed
  obtain ⟨actualCopy,observedSearch,observedReturn⟩ := intern_new_loop_split (n := searchSteps) (m := 3) observed
  obtain ⟨actualSearchBios,actualEntry⟩ := allSearch actualCopy observedSearch
  obtain ⟨_,_,_,_,actualReturnAll⟩ := intern_missing_copy_return_execution rep tokenRep scanRep missing nonempty scratchWord
    actualEntry code cs ss es forward sourceEnd destinationEnd codeSeparate tokenSeparate stackSeparate stackBound fields empty world
  obtain ⟨actualReturnBios,actualPost⟩ := actualReturnAll actual observedReturn
  exact ⟨by simpa only [List.nil_append] using bios_execution_append actualSearchBios actualReturnBios,actualPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_new_name_loop_uniform
