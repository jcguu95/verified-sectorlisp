import SectorLisp.X86.InternCompareCallerHead
import SectorLisp.X86.InternMatchReturn

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Any finite first-return execution on the actual matching JE209 branch
consists of JE/POP/RET exactly. Its RAM-loaded return state and full tail frame
are derived; caller IP may lie anywhere, including inside Intern itself. -/
theorem intern_match_tail_caller_return {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=209) (equal : st.flags.zero=true)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=3 ∧ InternMatchTailPost st out ∧ world=after ∧ events=[] := by
  have active := intern_caller_saved_stack_active stack
  obtain ⟨auxiliary,remaining,equalCount,guard,tail⟩ := intern_until_cpu_head code .matchBranch entry
    (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining (internMatchTail1 st) out world after events at tail
  have branchMemory : (internMatchTail1 st).memory=st.memory := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp]
  have branchSegments : (internMatchTail1 st).segments=st.segments := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp]
  have branchRegisters : (internMatchTail1 st).regs=st.regs := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp]
  have branchEntry : (internMatchTail1 st).ip=221 := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp,entry]
  have branchCode : RuntimeCodeLoaded (internMatchTail1 st) := by
    unfold RuntimeCodeLoaded
    rw [branchMemory,branchSegments]
    exact code
  have branchStack : (internMatchTail1 st).regs .sp=original.regs .sp-2 :=
    (congrFun branchRegisters .sp).trans stack
  have branchActive := intern_caller_saved_stack_active branchStack
  obtain ⟨popAuxiliary,retRemaining,popCount,popGuard,popTail⟩ :=
    intern_until_cpu_head branchCode .restore branchEntry (intern_caller_run_nonempty branchActive tail) tail
  change BiosExecutionUntil (internCallerBoundary original) retRemaining (internMatchTail2 st) out world after events at popTail
  have popCode : RuntimeCodeLoaded (internMatchTail2 st) := branchCode
  have popEntry : (internMatchTail2 st).ip=222 := by
    change (internMatchTail1 st).ip+1=222
    rw [branchEntry]
    rfl
  have popStack : (internMatchTail2 st).regs .sp=original.regs .sp := by
    change (internMatchTail1 st).regs .sp+2=original.regs .sp
    rw [branchStack]
    exact intern_saved_stack_pop _
  obtain ⟨retCount,retState,worldSame,eventSame,retIp,retSp⟩ :=
    intern_caller_return_exact popCode popEntry popStack popTail
  have countThree : count=3 := by omega
  obtain ⟨canonicalRun,canonicalPost⟩ := intern_match_tail_execution code entry equal
  have same : out=internMatchTail3 st := ArchitectureCore.full_trace_exact canonicalRun
    (by simpa only [countThree] using bios_until_steps run)
  refine ⟨countThree,?_,worldSame,eventSame⟩
  rw [same]
  exact canonicalPost

/-- Equal represented token/candidate spellings derive the real match flag.
Every arbitrary finite first-return execution then has exact comparison and
return cost, actual atom/saved pointer/caller RAM result and the full frame.
Neither a matching machine post nor a selected four-step run is assumed. -/
theorem intern_matching_name_caller_return {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (candidateWord : st.regs .ax=BitVec.ofNat 16 symbol)
    (savedScratch : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch)
    (es : st.segments .es=st.segments .ds)
    (counter : st.regs .cx=BitVec.ofNat 16 (name.length+1))
    (forward : st.flags.direction=false) (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=4 ∧ InternMatchedReturnPost st out scratch symbol (name.length+1) ∧ world=after ∧ events=[] := by
  obtain ⟨remaining,compareCount,comparePrefix,tail,compareEntry,compareStack,compareMemory,compareSegments⟩ :=
    intern_compare_caller_head code entry (intern_caller_saved_stack_active stack) run
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ :=
    intern_token_compare_execution token candidate source destination es counter forward code entry world
  obtain ⟨prefixBios,comparePost⟩ := all (FullCore.execute .repeCmpsb 2 st) (bios_prefix_steps comparePrefix)
  have compareCode : RuntimeCodeLoaded (FullCore.execute .repeCmpsb 2 st) := by
    unfold RuntimeCodeLoaded
    rw [compareMemory,compareSegments]
    exact code
  obtain ⟨tailCount,tailPost,worldSame,eventSame⟩ := intern_match_tail_caller_return
    compareCode compareEntry comparePost.equal (compareStack.trans stack) tail
  have countFour : count=4 := by omega
  obtain ⟨ignoredOut,existsFull,existsFullBios,existsFullPost,allFull⟩ :=
    intern_matching_name_return_execution token candidate source destination candidateWord savedScratch es counter forward code entry world
  obtain ⟨actualBios,post⟩ := allFull out (by simpa only [countFour] using bios_until_steps run)
  exact ⟨countFour,post,worldSame,eventSame⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_match_tail_caller_return
#print axioms SectorLisp.X86.intern_matching_name_caller_return
