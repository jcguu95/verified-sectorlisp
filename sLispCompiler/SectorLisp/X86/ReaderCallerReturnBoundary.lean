import SectorLisp.X86.ReaderCallerBoundary
import SectorLisp.X86.GetListNilReturn
import SectorLisp.X86.GetTokenCallerReturn

namespace SectorLisp.X86

/-- A generic operational guard excludes a zero-length observed run. -/
theorem reader_boundary_until_nonempty {halt : State → Prop} {count : Nat}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬halt st) (run : BiosExecutionUntil halt count st out world after events) : count≠0 := by
  intro equal
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- Consume an actual shared NIL XOR/RET under the caller's operational
boundary. The real XOR auxiliary choice is retained; counts, worlds, events
and complete NIL frame follow from this same trace. -/
theorem get_list_nil_boundary_return {semantic : AssemblyLisp.EvalState}
    {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt)
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=371)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil halt count st out world after events) :
    count=2 ∧ world=after ∧ events=[] ∧
      ∃ auxiliary : Bool, out=getListNilReturn auxiliary st ∧ GetListNilReturnPost semantic st out := by
  have active := reader_caller_boundary_same_active boundary stack
  obtain ⟨auxiliary,firstCount,firstCost,firstTail⟩ := get_list_until_cpu_head code .nilValue entry
    (reader_boundary_until_nonempty active run) run
  have nextCode : RuntimeCodeLoaded (getListNilValue auxiliary st) := code
  have nextEntry : (getListNilValue auxiliary st).ip=373 := by
    change st.ip+2=373
    rw [entry]
    rfl
  have nextStack : (getListNilValue auxiliary st).regs .sp=original.regs .sp := stack
  have nextActive := reader_caller_boundary_same_active boundary nextStack
  obtain ⟨returnAux,remaining,returnCost,tail⟩ := get_list_until_cpu_head nextCode .nilReturn nextEntry
    (reader_boundary_until_nonempty nextActive firstTail) firstTail
  have fixed : RuntimeCore.execute returnAux (getListSiteInstruction .nilReturn) 1
      (getListNilValue auxiliary st)=getListNilReturn auxiliary st := rfl
  simp only [getListSiteLength] at tail
  rw [fixed] at tail
  have stopped : halt (getListNilReturn auxiliary st) := boundary.stopped _ (by
    change st.regs .sp+2=original.regs .sp+2
    rw [stack])
  obtain ⟨remainingZero,sameOut,sameAfter,empty⟩ := bios_until_at_stop tail stopped
  have full := get_list_nil_return_execution rep code entry world auxiliary
  refine ⟨by omega,sameAfter,empty,auxiliary,sameOut.symm,?_⟩
  rw [←sameOut]
  exact full.2.2

/-- The actual scanner terminator/XCHG/RET suffix supports the same
operational caller boundary without equating strict and exact predicates. -/
theorem get_token_boundary_until_return {semantic : AssemblyLisp.EvalState}
    {original st out : State} {halt : State → Prop} {scratch count : Nat} {token : List Byte}
    {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt) (covered : 2≤(original.regs .sp).toNat)
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (zero : readByteReg st .bh=0) (code : RuntimeCodeLoaded st) (entry : st.ip=118)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (high : 32768+4*semantic.data.next≤(st.regs .di).toNat)
    (upper : (st.regs .sp).toNat+1<32768)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      BiosExecutionPrefix halt 3 st (getTokenReturn st) world world [] ∧
      BiosExecutionUntil halt remaining (getTokenReturn st) out world after events ∧
      ArchitectureCore.Steps 3 st (getTokenReturn st) ∧
      GetTokenReturnPost semantic st (getTokenReturn st) scratch token ∧
      (getTokenReturn st).regs .sp=original.regs .sp ∧
      ¬halt (getTokenReturn st) := by
  have active := reader_caller_boundary_saved_active boundary covered stack
  obtain ⟨firstAux,firstCount,firstCost,firstTail⟩ := get_token_until_cpu_head code .terminate entry
    (reader_boundary_until_nonempty active run) run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .terminate) 2 st=getTokenTerminate st := rfl
  simp only [getTokenSiteLength] at firstTail
  rw [firstFixed] at firstTail
  have termPost := (get_token_terminate_execution code entry world).2.2.1
  have termCode := get_token_terminate_code code cs rep.heap.ds (by omega)
  have termStack : (getTokenTerminate st).regs .sp=original.regs .sp-2 :=
    (congrFun termPost.registers .sp).trans stack
  have termActive := reader_caller_boundary_saved_active boundary covered termStack
  obtain ⟨secondAux,secondCount,secondCost,secondTail⟩ := get_token_until_cpu_head termCode .restore termPost.entry
    (reader_boundary_until_nonempty termActive firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .restore) 1 (getTokenTerminate st)=getTokenRestore st := rfl
  simp only [getTokenSiteLength] at secondTail
  rw [secondFixed] at secondTail
  have restoreCode : RuntimeCodeLoaded (getTokenRestore st) := termCode
  have restoreEntry : (getTokenRestore st).ip=121 := by
    change (getTokenTerminate st).ip+1=121
    rw [termPost.entry]
    rfl
  have restoreStack : (getTokenRestore st).regs .sp=original.regs .sp-2 := termStack
  have restoreActive := reader_caller_boundary_saved_active boundary covered restoreStack
  obtain ⟨thirdAux,remaining,thirdCost,tail⟩ := get_token_until_cpu_head restoreCode .returned restoreEntry
    (reader_boundary_until_nonempty restoreActive secondTail) secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .returned) 1 (getTokenRestore st)=getTokenReturn st := rfl
  simp only [getTokenSiteLength] at tail
  rw [thirdFixed] at tail
  have first : RuntimeCore.Step st (getTokenTerminate st) :=
    ⟨false,get_token_site_step code .terminate entry false⟩
  have second : RuntimeCore.Step (getTokenTerminate st) (getTokenRestore st) :=
    ⟨false,get_token_site_step termCode .restore termPost.entry false⟩
  have third : RuntimeCore.Step (getTokenRestore st) (getTokenReturn st) :=
    ⟨false,get_token_site_step restoreCode .returned restoreEntry false⟩
  have guarded : BiosExecutionPrefix halt 3 st (getTokenReturn st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append (bios_prefix_cpu_one active first world)
      (bios_prefix_append (bios_prefix_cpu_one termActive second world) (bios_prefix_cpu_one restoreActive third world))
  have full := get_token_return_execution rep prefixRep destination zero code entry cs ss high upper world
  have returnedStack : (getTokenReturn st).regs .sp=original.regs .sp := by
    rw [full.2.2.1.stack,stack]
    exact intern_saved_stack_pop (original.regs .sp)
  exact ⟨remaining,by omega,guarded,tail,full.1,full.2.2.1,returnedStack,
    reader_caller_boundary_same_active boundary returnedStack⟩


end SectorLisp.X86

#print axioms SectorLisp.X86.reader_boundary_until_nonempty
#print axioms SectorLisp.X86.get_list_nil_boundary_return
#print axioms SectorLisp.X86.get_token_boundary_until_return
