import SectorLisp.X86.AssocCountObservedLoop
import SectorLisp.X86.RuntimeSpareRep

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem assoc_enter_observed_heap {before out : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (frame : AssocLoopFrame before out) : MachineHeap out heap next := by
  refine ⟨(congrFun frame.segments .ds).trans rep.ds,rep.capacity,
    (frame.registers .cx (by decide) (by decide)).trans rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr found
  simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.encoded address car cdr found

/-- Actual Assoc374 MOV entry precedes the finite first-binding lookup loop.
The arbitrary observed run supplies its own MOV and remainder; semantic loop
induction derives the miss count. Only afterwards does the counted FullCore
trace identify the actual endpoint and full original caller/heap post.
No matching observed count or successful lookup-machine premise is assumed. -/
theorem assoc_semantic_observed_first_return {heap : Heap} {frontier count : Nat}
    {before actual : State} {key environment result : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (meaning : AssemblyLisp.Assoc heap key environment result)
    (rep : MachineHeap before heap frontier) (code : RuntimeCodeLoaded before) (entry : before.ip=374)
    (keyBound : PtrInHeap frontier key) (keyWord : before.regs .ax=encodePtr key)
    (environmentWord : before.regs .dx=encodePtr environment)
    (bx : before.regs .bx=2) (es : before.segments .es=before.segments .ds)
    (forward : before.flags.direction=false) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual world after events) :
    ∃ misses, AssemblyLisp.AssocCount heap key environment result misses ∧ count=4*misses+8 ∧
      AssocPost before actual heap frontier result ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  obtain ⟨loopCount,enterCost,tail,loopCode,frame,loopIp,loopEnvironment⟩ :=
    assoc_bounded_until_enter code entry (Nat.le_refl _) (fun machine below crossed => by omega) observed
  have loopHeap := assoc_enter_observed_heap rep frame
  have stack := frame.registers .sp (by decide) (by decide)
  have pre : AssocPre (assocEnter before) heap frontier key environment := by
    refine ⟨loopHeap,loopCode,loopIp,keyBound,
      (frame.registers .ax (by decide) (by decide)).trans keyWord,loopEnvironment.trans environmentWord,
      (frame.registers .bx (by decide) (by decide)).trans bx,?_,
      frame.direction.trans forward,(congrFun frame.segments .cs).trans cs,
      (congrFun frame.segments .ss).trans ss,?_,?_⟩
    · rw [frame.segments]
      exact es
    · rw [stack]
      exact lower
    · rw [stack]
      exact upper
  have loopFirst : BiosExecutionUntil
      (fun machine => ((assocEnter before).regs .sp).toNat<(machine.regs .sp).toNat)
      loopCount (assocEnter before) actual world after events := by
    simpa only [stack] using tail
  obtain ⟨misses,counted,loopCost,loopPost,worldSame,eventsSame,loopCpu,loopBios⟩ :=
    assoc_semantic_loop_observed_refines meaning pre loopFirst
  have cost : count=4*misses+8 := by omega
  obtain ⟨canonical,reference,post⟩ := assoc_count_refines counted rep code entry keyBound keyWord environmentWord
    bx es forward cs ss lower upper
  have cpu := bios_until_steps observed
  have countedCpu : ArchitectureCore.Steps (4*misses+8) before actual := by
    simpa only [cost] using cpu
  have same := ArchitectureCore.full_trace_exact reference countedCpu
  rw [←same] at post
  exact ⟨misses,counted,cost,post,worldSame,eventsSame,cpu,bios_until_raw observed⟩

/-- The actual Assoc first return retains the complete runtime names/spare
representation at its observed endpoint. The heap/atomic/cache post is derived
from the real readonly lookup frame; exact silent world/events and actual
return count are conclusions of finite semantic lookup induction. -/
theorem runtime_assoc_semantic_observed_first_return {semantic : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit count : Nat} {key environment result : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (meaning : AssemblyLisp.Assoc semantic.eval.data.heap key environment result)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before) (entry : before.ip=374)
    (keyBound : PtrInHeap semantic.eval.data.next key) (keyWord : before.regs .ax=encodePtr key)
    (environmentWord : before.regs .dx=encodePtr environment)
    (bx : before.regs .bx=2) (es : before.segments .es=before.segments .ds)
    (forward : before.flags.direction=false) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual world after events) :
    ∃ misses, AssemblyLisp.AssocCount semantic.eval.data.heap key environment result misses ∧
      count=4*misses+8 ∧ AssocPost before actual semantic.eval.data.heap semantic.eval.data.next result ∧
      RuntimeSpareRep semantic actual limit ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  obtain ⟨misses,counted,cost,post,worldSame,eventsSame,cpu,bios⟩ := assoc_semantic_observed_first_return meaning
    rep.runtime.evaluation.heap code entry keyBound keyWord environmentWord bx es forward cs ss lower upper observed
  have actualRep := runtime_spare_readonly_rep rep (eval_memory_assoc rep.runtime.evaluation post)
    post.memory post.segments
  exact ⟨misses,counted,cost,post,actualRep,worldSame,eventsSame,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.assoc_semantic_observed_first_return
#print axioms SectorLisp.X86.runtime_assoc_semantic_observed_first_return
