import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternCopyReturn

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Any arbitrary finite caller-return execution at REP219 consists of the
actual copy, POP and RET. Explicit initial bounds separate the destination
from code/caller words; the appended RAM and whole return frame are derived.
No copied output memory, successful post, or selected three-step run is given. -/
theorem intern_copy_caller_return {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish length : Nat}
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 finish)
    (counter : st.regs .cx=BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction=false) (ds : st.segments .ds=0x7c0)
    (es : st.segments .es=0x7c0) (ss : st.segments .ss=0x7c0) (cs : st.segments .cs=0x7c0)
    (sourceEnd : scratch+length+1<65536) (destinationEnd : finish+length+1<32768)
    (codeSeparate : 471≤finish) (stackSeparate : finish+length+1≤(st.regs .sp).toNat)
    (stackBound : (st.regs .sp).toNat+3<32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip=219)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=3 ∧ RuntimeCodeLoaded out ∧ InternCopyReturnPost st out ∧ world=after ∧ events=[] := by
  have active := intern_caller_saved_stack_active stack
  obtain ⟨auxiliary,remaining,copyCount,guard,tail⟩ := intern_until_cpu_head code .copyName entry
    (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining (internCopy st) out world after events at tail
  have copiedCode := intern_copy_runtime_loaded code cs source destination counter forward ds es
    sourceEnd destinationEnd codeSeparate
  have copiedStack : (internCopy st).regs .sp=original.regs .sp-2 :=
    ((intern_copy_data_frame st).1 .sp (by decide) (by decide) (by decide)).trans stack
  have copiedEntry : (internCopy st).ip=221 := by
    rw [internCopy,execute_repMovsb]
    change st.ip+2=221
    rw [entry]
    rfl
  have copiedActive := intern_caller_saved_stack_active copiedStack
  obtain ⟨popAuxiliary,retRemaining,popCount,popGuard,popTail⟩ := intern_until_cpu_head copiedCode .restore copiedEntry
    (intern_caller_run_nonempty copiedActive tail) tail
  change BiosExecutionUntil (internCallerBoundary original) retRemaining (internRestoreFrontier st) out world after events at popTail
  have popCode : RuntimeCodeLoaded (internRestoreFrontier st) := copiedCode
  have popEntry : (internRestoreFrontier st).ip=222 := by
    change (internCopy st).ip+1=222
    rw [copiedEntry]
    rfl
  have popStack : (internRestoreFrontier st).regs .sp=original.regs .sp := by
    change (internCopy st).regs .sp+2=original.regs .sp
    rw [copiedStack]
    exact intern_saved_stack_pop _
  obtain ⟨retCount,retState,worldSame,eventSame,retIp,retSp⟩ :=
    intern_caller_return_exact popCode popEntry popStack popTail
  have countThree : count=3 := by omega
  obtain ⟨canonicalRun,canonicalBios,canonicalCode,canonicalPost,all⟩ :=
    intern_copy_return_execution source destination counter forward ds es ss cs sourceEnd destinationEnd
      codeSeparate stackSeparate stackBound code entry world
  obtain ⟨actualBios,outCode,post⟩ := all out (by simpa only [countThree] using bios_until_steps run)
  exact ⟨countThree,outCode,post,worldSame,eventSame⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_copy_caller_return
