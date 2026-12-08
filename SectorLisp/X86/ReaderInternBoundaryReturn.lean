import SectorLisp.X86.ReaderCallerBoundary
import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternCopyReturn

namespace SectorLisp.X86

private theorem boundary_return_nonempty {halt : State → Prop} {count : Nat}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬halt st) (run : BiosExecutionUntil halt count st out world after events) : count≠0 := by
  intro equal
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- Actual RET222 under any operational caller boundary consumes exactly
one fetched instruction, then loads the caller IP from actual RAM. The real
SP increment establishes stop; no exact/strict predicate equivalence is used. -/
theorem reader_intern_boundary_return {halt : State → Prop} {count : Nat}
    {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt)
    (code : RuntimeCodeLoaded st) (entry : st.ip=222)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil halt count st out world after events) :
    count=1 ∧ out=execute .ret 1 st ∧ world=after ∧ events=[] ∧
      out.ip=loadWord st .ss (st.regs .sp) ∧ out.regs .sp=original.regs .sp+2 := by
  have active := reader_caller_boundary_same_active boundary stack
  obtain ⟨auxiliary,remaining,cost,guard,tail⟩ := intern_until_cpu_head code .returnCaller entry
    (boundary_return_nonempty active run) run
  change BiosExecutionUntil halt remaining (execute .ret 1 st) out world after events at tail
  have stopped : halt (execute .ret 1 st) := boundary.stopped _ (by
    change st.regs .sp+2=original.regs .sp+2
    rw [stack])
  obtain ⟨zero,same,worldSame,eventSame⟩ := bios_until_at_stop tail stopped
  refine ⟨by omega,same.symm,worldSame,eventSame,?_,?_⟩
  · rw [←same]
    rfl
  · rw [←same]
    change st.regs .sp+2=original.regs .sp+2
    rw [stack]

/-- Actual POP CX221 restores the saved heap frontier, then RET222 returns.
The two real heads derive their count and endpoint under the same boundary;
non-wrapping saved-slot activity follows from the original entry bound. -/
theorem reader_intern_restore_boundary_return {halt : State → Prop} {count : Nat}
    {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt) (covered : 2≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=221)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil halt count st out world after events) :
    count=2 ∧ out=execute .ret 1 (execute (.pop .cx) 1 st) ∧ world=after ∧ events=[] ∧
      out.regs .sp=original.regs .sp+2 ∧ out.memory=st.memory ∧ out.segments=st.segments := by
  have active := reader_caller_boundary_saved_active boundary covered stack
  obtain ⟨auxiliary,remaining,cost,guard,tail⟩ := intern_until_cpu_head code .restore entry
    (boundary_return_nonempty active run) run
  change BiosExecutionUntil halt remaining (execute (.pop .cx) 1 st) out world after events at tail
  have poppedCode : RuntimeCodeLoaded (execute (.pop .cx) 1 st) := code
  have poppedEntry : (execute (.pop .cx) 1 st).ip=222 := by
    change st.ip+1=222
    rw [entry]
    rfl
  have poppedStack : (execute (.pop .cx) 1 st).regs .sp=original.regs .sp := by
    change st.regs .sp+2=original.regs .sp
    rw [stack]
    exact intern_saved_stack_pop _
  obtain ⟨retCount,retState,worldSame,eventSame,retIp,retSp⟩ :=
    reader_intern_boundary_return boundary poppedCode poppedEntry poppedStack tail
  refine ⟨by omega,retState,worldSame,eventSame,retSp,?_,?_⟩ <;> rw [retState] <;> rfl

/-- Actual REP219/POP CX221/RET222 yields the complete copied RAM and return
post under any operational caller boundary. Initial copy/stack/code bounds
supply all conditions; no copied output or chosen three-step run is assumed. -/
theorem reader_intern_copy_boundary_return {halt : State → Prop} {count : Nat}
    {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish length : Nat}
    (boundary : ReaderCallerBoundary original halt) (covered : 2≤(original.regs .sp).toNat)
    (source : st.regs .si=BitVec.ofNat 16 scratch) (destination : st.regs .di=BitVec.ofNat 16 finish)
    (counter : st.regs .cx=BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction=false) (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (ss : st.segments .ss=0x7c0) (cs : st.segments .cs=0x7c0)
    (sourceEnd : scratch+length+1<65536) (destinationEnd : finish+length+1<32768)
    (codeSeparate : 471≤finish) (stackSeparate : finish+length+1≤(st.regs .sp).toNat)
    (stackBound : (st.regs .sp).toNat+3<32768) (code : RuntimeCodeLoaded st) (entry : st.ip=219)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil halt count st out world after events) :
    count=3 ∧ RuntimeCodeLoaded out ∧ InternCopyReturnPost st out ∧ world=after ∧ events=[] := by
  have active := reader_caller_boundary_saved_active boundary covered stack
  obtain ⟨auxiliary,remaining,copyCost,guard,tail⟩ := intern_until_cpu_head code .copyName entry
    (boundary_return_nonempty active run) run
  change BiosExecutionUntil halt remaining (internCopy st) out world after events at tail
  have copiedCode := intern_copy_runtime_loaded code cs source destination counter forward ds es
    sourceEnd destinationEnd codeSeparate
  have copiedStack : (internCopy st).regs .sp=original.regs .sp-2 :=
    ((intern_copy_data_frame st).1 .sp (by decide) (by decide) (by decide)).trans stack
  have copiedEntry : (internCopy st).ip=221 := by
    rw [internCopy,execute_repMovsb]
    change st.ip+2=221
    rw [entry]
    rfl
  obtain ⟨restoreCount,restoreState,worldSame,eventSame,restoredSp,memory,segs⟩ :=
    reader_intern_restore_boundary_return boundary covered copiedCode copiedEntry copiedStack tail
  have countThree : count=3 := by omega
  obtain ⟨canonicalRun,canonicalBios,canonicalCode,canonicalPost,all⟩ :=
    intern_copy_return_execution source destination counter forward ds es ss cs sourceEnd destinationEnd
      codeSeparate stackSeparate stackBound code entry world
  obtain ⟨actualBios,outCode,post⟩ := all out (by simpa only [countThree] using bios_until_steps run)
  exact ⟨countThree,outCode,post,worldSame,eventSame⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_intern_boundary_return
#print axioms SectorLisp.X86.reader_intern_restore_boundary_return
#print axioms SectorLisp.X86.reader_intern_copy_boundary_return
