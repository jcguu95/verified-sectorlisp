import SectorLisp.X86.EvconReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem skip_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem skip_split {n m : Nat} {st out : State}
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

def evconSkip (st : State) := execute (.mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩)) 2 st
def evconSkipped (auxiliary : Bool) (st : State) := evconSkip (evconReturnDispatch auxiliary st)

theorem evcon_skip_result (st : State) :
    (evconSkip st).regs .di = loadWord st .ds (st.regs .bx+st.regs .di) ∧
    (evconSkip st).memory = st.memory ∧ (evconSkip st).segments = st.segments ∧
    (evconSkip st).flags = st.flags ∧
    (∀ reg, reg ≠ .di → (evconSkip st).regs reg = st.regs reg) := by
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · simp [evconSkip,execute,readOperand,writeOperand,effectiveOffset,setReg,setIp]
  · intro reg apart
    cases reg <;> simp_all [evconSkip,execute,writeOperand,setReg,setIp]

theorem evcon_skip_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (evconSkip st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,rep.heap.encoded⟩

structure EvconSkipPost (semantic : AssemblyLisp.EvalState) (before out : State) (tail : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 390
  clauses : out.regs .di = encodePtr tail
  clausesBound : PtrInHeap semantic.data.next tail
  stack : out.regs .sp = before.regs .sp+2
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .di → reg ≠ .sp → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- NIL predicate results consume the actual saved clauses word and refetch
its current CDR. The next loop pointer is not taken from the old predicate
input heap, matching the original Evcon skipped rule. -/
theorem evcon_skip_entry {semantic : AssemblyLisp.EvalState} {st : State} {clauses ignored tail : Ptr}
    (rep : EvalMemoryRep semantic st)
    (current : AssemblyLisp.fetch semantic clauses = some (ignored,tail))
    (saved : loadWord st .ss (st.regs .sp) = encodePtr clauses) (nil : st.regs .ax = 0)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397) (bx : st.regs .bx = 2) (auxiliary : Bool) :
    ArchitectureCore.Steps 4 st (evconSkipped auxiliary st) ∧
    EvconSkipPost semantic st (evconSkipped auxiliary st) tail ∧
    (∀ actual, ArchitectureCore.Steps 1 (evconReturnDispatch auxiliary st) actual →
      EvconSkipPost semantic st actual tail) := by
  have frame := evcon_return_frame auxiliary st
  have sourceRep := evcon_return_eval_memory rep auxiliary
  have sourceCode : RuntimeCodeLoaded (evconReturnDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceEntry : (evconReturnDispatch auxiliary st).ip = 388 := by
    change (evconReturnDispatch auxiliary st).ip = BitVec.ofNat 16 388
    simpa only [if_pos nil] using evcon_return_ip entry auxiliary
  have words := assembly_fetch_words sourceRep current
  have readTail : loadWord (evconReturnDispatch auxiliary st) .ds
      ((evconReturnDispatch auxiliary st).regs .bx+(evconReturnDispatch auxiliary st).regs .di) = encodePtr tail := by
    rw [frame.registers .bx (by decide) (by decide),bx,frame.clauses,saved,BitVec.add_comm]
    exact words.2.2
  have result := evcon_skip_result (evconReturnDispatch auxiliary st)
  have finalEntry : (evconSkipped auxiliary st).ip = 390 := by
    simp [evconSkipped,evconSkip,execute,writeOperand,setReg,setIp,sourceEntry]
  have finalCode : RuntimeCodeLoaded (evconSkipped auxiliary st) := sourceCode
  have post : EvconSkipPost semantic st (evconSkipped auxiliary st) tail :=
    ⟨evcon_skip_eval_memory sourceRep,finalCode,finalEntry,result.1.trans readTail,words.1.2,
      (result.2.2.2.2 .sp (by decide)).trans frame.stack,result.2.1.trans frame.memory,
      result.2.2.1.trans frame.segments,
      (fun reg apartDi apartSp => (result.2.2.2.2 reg apartDi).trans (frame.registers reg apartDi apartSp)),
      (congrArg (fun flags => flags.direction) result.2.2.2.1).trans frame.direction,
      (congrArg (fun flags => flags.interrupt) result.2.2.2.1).trans frame.interrupt,
      (congrArg (fun flags => flags.trap) result.2.2.2.1).trans frame.trap⟩
  have action : ArchitectureCore.Steps 1 (evconReturnDispatch auxiliary st) (evconSkipped auxiliary st) :=
    .succ (ArchitectureCore.base_step_lift ⟨false,evcon_return_site_step sourceCode .skip sourceEntry false⟩) (.zero _)
  refine ⟨skip_append (evcon_return_steps loaded entry auxiliary) action,post,?_⟩
  intro actual observed
  cases observed with
  | succ instruction final =>
    obtain ⟨choice,equal⟩ := evcon_return_site_cases sourceCode .skip sourceEntry instruction
    have fixed : RuntimeCore.execute choice (evconReturnSiteInstruction .skip) 2
        (evconReturnDispatch auxiliary st) = evconSkipped auxiliary st := rfl
    cases final
    rw [equal.trans fixed]
    exact post

/-- Every observed four-step NIL return/skip path has the same semantic tail
entry contract, even when TEST's auxiliary flag differs from the witness. -/
theorem evcon_skip_actual {semantic : AssemblyLisp.EvalState} {st out : State} {clauses ignored tail : Ptr}
    (rep : EvalMemoryRep semantic st) (current : AssemblyLisp.fetch semantic clauses = some (ignored,tail))
    (saved : loadWord st .ss (st.regs .sp) = encodePtr clauses) (nil : st.regs .ax = 0)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397) (bx : st.regs .bx = 2)
    (actual : ArchitectureCore.Steps 4 st out) : EvconSkipPost semantic st out tail := by
  obtain ⟨middle,first,suffix⟩ := skip_split (n := 3) (m := 1) actual
  obtain ⟨auxiliary,equal⟩ := evcon_return_actual loaded entry first
  subst middle
  exact (evcon_skip_entry rep current saved nil loaded entry bx auxiliary).2.2 out suffix

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_skip_result
#print axioms SectorLisp.X86.evcon_skip_eval_memory
#print axioms SectorLisp.X86.evcon_skip_entry
#print axioms SectorLisp.X86.evcon_skip_actual
