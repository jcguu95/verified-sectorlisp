import SectorLisp.X86.EvalCellHeader
import SectorLisp.X86.CarMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem quote_tail_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

def evalQuoteBranch (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .quoteBranch) 2 st
def evalQuoteTail (st : State) := car2 (evalQuoteBranch st)

theorem eval_quote_branch_frame (st : State) : EvalReadOnly st (evalQuoteBranch st) := by
  have frame : ∀ nextIp : Word, EvalReadOnly st (setIp st nextIp) := by
    intro nextIp
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold evalQuoteBranch
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  by_cases branch : conditionHolds st.flags .equal = true
  · simp only [if_pos branch]
    exact frame _
  · simp only [if_neg branch]
    exact frame _

theorem eval_quote_branch_ip {st : State} (entry : st.ip = 422) (zero : st.flags.zero = true) :
    (evalQuoteBranch st).ip = 385 := by
  unfold evalQuoteBranch
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,zero,setIp]
  simp [entry]

/-- The actual JE422 transfers to Car385; the MOV/RET suffix consumes the
real argument pointer and the original return word, preserving all RAM. -/
theorem eval_quote_tail_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {arguments value rest : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic arguments = some (value,rest))
    (argumentWord : st.regs .di = encodePtr arguments) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 422) (zero : st.flags.zero = true) :
    ArchitectureCore.Steps 3 st (evalQuoteTail st) ∧
    AssocPost st (evalQuoteTail st) semantic.data.heap semantic.data.next value ∧
    EvalMemoryRep semantic (evalQuoteTail st) ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual →
      AssocPost st actual semantic.data.heap semantic.data.next value ∧ EvalMemoryRep semantic actual) := by
  have frame := eval_quote_branch_frame st
  have sourceRep := eval_readonly_memory rep frame
  have sourceCode : RuntimeCodeLoaded (evalQuoteBranch st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceEntry := eval_quote_branch_ip entry zero
  have branch : ArchitectureCore.Steps 1 st (evalQuoteBranch st) :=
    .succ (ArchitectureCore.base_step_lift ⟨false,eval_cell_site_step loaded .quoteBranch entry false⟩) (.zero _)
  have suffix := car_execution sourceRep cell ((congrFun frame.registers .di).trans argumentWord) sourceCode sourceEntry
  have post := assoc_post_transport (eval_readonly_assoc_frame frame) suffix.2.1
  refine ⟨quote_tail_append branch suffix.1,post,suffix.2.2.1,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    have same := eval_cell_site_exact loaded .quoteBranch entry first
    cases same
    have observedSuffix := suffix.2.2.2 actual tail
    exact ⟨assoc_post_transport (eval_readonly_assoc_frame frame) observedSuffix.1,observedSuffix.2⟩

/-- The shared header changes AX/SI/DI but retains every saved stack word.
Its frame transports the CAR/RET result to the original expression state. -/
theorem eval_quote_header_post_transport {before middle out : State} {heap : Heap} {next : Nat} {value : Ptr}
    (frame : EvalCellFrame before middle) (post : AssocPost middle out heap next value) :
    AssocPost before out heap next value := by
  have stack := frame.registers .sp (by decide) (by decide) (by decide)
  refine ⟨post.heapRep,post.resultWord,post.resultBound,?_,?_,post.memory.trans frame.memory,
    post.segments.trans frame.segments,?_,post.direction.trans frame.direction,
    post.interrupt.trans frame.interrupt,post.trap.trans frame.trap⟩
  · rw [post.returned,stack]
    unfold loadWord
    rw [frame.memory,frame.segments]
  · rw [post.stack,stack]
  · intro reg apartAx apartDi apartSi apartSp
    exact (post.registers reg apartAx apartDi apartSi apartSp).trans
      (frame.registers reg apartAx apartSi apartDi)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_quote_branch_frame
#print axioms SectorLisp.X86.eval_quote_branch_ip
#print axioms SectorLisp.X86.eval_quote_tail_execution
#print axioms SectorLisp.X86.eval_quote_header_post_transport
