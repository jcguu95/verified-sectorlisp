import SectorLisp.X86.PairlisBody

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem pairlis_iteration_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

/-- Control-only TEST/branch frames reconstruct the state-indexed evaluator
representation from its memory, DS/frontier and cache fields. -/
theorem pairlis_control_eval_memory {semantic : AssemblyLisp.EvalState} {before after : State}
    (rep : EvalMemoryRep semantic before) (frame : PairlisControlFrame before after) :
    EvalMemoryRep semantic after := by
  refine ⟨?_,?_,(congrFun frame.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun frame.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr cell
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr cell
  · intro symbol car cdr defined
    have represented := rep.atomic symbol car cdr defined
    refine ⟨represented.1,represented.2.1,?_⟩
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using represented.2.2

private theorem pairlis_control_code {before after : State} (loaded : RuntimeCodeLoaded before)
    (frame : PairlisControlFrame before after) : RuntimeCodeLoaded after := by
  intro i bound
  simpa [frame.memory,frame.segments] using loaded i bound

/-- A fetched parameter cell has a nonzero, bounded assembly encoding. This
uses the source domain/capacity, not a convenient branch-output assumption. -/
theorem pairlis_parameter_word_nonzero {st : State} {heap : Heap} {next : Nat}
    {parameters car cdr : Ptr} (rep : MachineHeap st heap next)
    (cell : Lisp.fetch heap parameters = some (car,cdr))
    (word : st.regs .di = encodePtr parameters) : st.regs .di ≠ 0 := by
  cases parameters with
  | atom symbol => cases cell
  | cell address =>
    have allocated := rep.domain address car cdr cell
    have bound : address < 8192 := by have := rep.capacity; omega
    intro zero
    have equal := congrArg BitVec.toNat (word.symm.trans zero)
    change (encodeCell address).toNat = (0 : Word).toNat at equal
    rw [encodeCell_toNat bound,show (0 : Word).toNat=0 from by decide] at equal
    omega

theorem pairlis_nonempty_dispatch_ip {st : State} (entry : st.ip = 344)
    (nonzero : st.regs .di ≠ 0) (auxiliary : Bool) :
    (pairlisDispatch auxiliary st).ip = 348 := by
  have zero : (pairlisTest auxiliary st).flags.zero = false := by
    cases flag : (pairlisTest auxiliary st).flags.zero with
    | false => exact flag
    | true => exact False.elim (nonzero ((pairlis_test_zero auxiliary st).mp flag))
  rw [pairlis_dispatch_ip auxiliary entry,zero]
  rfl

structure PairlisIterationPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (p q ps qs environment : Ptr) : Prop where
  representation : EvalMemoryRep (pairlisBindingState semantic p q environment) out
  code : RuntimeCodeLoaded out
  entry : out.ip = 344
  parameters : out.regs .di = encodePtr ps
  arguments : out.regs .si = encodePtr qs
  newEnvironment : out.regs .dx = encodePtr (.cell (semantic.data.next+1))
  argument : out.regs .ax = encodePtr q
  stack : out.regs .sp = before.regs .sp
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset

/-- Transport the whole body post across the actual read-only dispatch. TEST
may change status flags, so only DF/IF/TF are transported to the original input. -/
theorem pairlis_body_post_transport {semantic : AssemblyLisp.EvalState} {before middle out : State}
    {p q ps qs environment : Ptr} (frame : PairlisControlFrame before middle)
    (post : PairlisBodyPost semantic middle out p q ps qs environment) :
    PairlisIterationPost semantic before out p q ps qs environment := by
  refine ⟨post.representation,post.code,post.entry,post.parameters,post.arguments,
    post.newEnvironment,post.argument,post.stack.trans (congrFun frame.registers .sp),
    post.bx.trans (congrFun frame.registers .bx),post.segments.trans frame.segments,
    (congrArg Flags.direction post.flags).trans frame.direction,
    (congrArg Flags.interrupt post.flags).trans frame.interrupt,
    (congrArg Flags.trap post.flags).trans frame.trap,?_⟩
  intro offset above bounded
  have middleAbove : (middle.regs .sp).toNat ≤ offset.toNat := by
    rw [frame.registers]
    exact above
  have preserved := post.callerWords offset middleAbove bounded
  simpa [loadWord,frame.memory,frame.segments] using preserved

def pairlisIteration (auxiliary : Bool) (st : State) := pairlisBody (pairlisDispatch auxiliary st)

/-- The complete nonempty iteration consumes exactly TEST/JZ plus the 23-step
body. Every admitted TEST AF gives a real trace and the same semantic/frame
post. The complete 23-step suffix is exact after the actual AF is fixed. -/
theorem pairlis_iteration_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (auxiliary : Bool) :
    ArchitectureCore.Steps 25 st (pairlisIteration auxiliary st) ∧
    PairlisIterationPost semantic st (pairlisIteration auxiliary st) p q ps qs environment ∧
    (∀ out, ArchitectureCore.Steps 23 (pairlisDispatch auxiliary st) out →
      out = pairlisIteration auxiliary st) := by
  have nonzero := pairlis_parameter_word_nonzero rep.heap parameterCell parameterWord
  have frame := pairlis_dispatch_frame auxiliary st
  have prefixRep := pairlis_control_eval_memory rep frame
  have prefixCode := pairlis_control_code loaded frame
  have prefixEntry := pairlis_nonempty_dispatch_ip entry nonzero auxiliary
  have prefixLower : 516 ≤ ((pairlisDispatch auxiliary st).regs .sp).toNat := by
    rw [frame.registers]
    exact lower
  have prefixUpper : ((pairlisDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [frame.registers]
    exact upper
  have prefixAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisDispatch auxiliary st).regs .sp).toNat-4 := by
    rw [frame.registers]
    exact atomicBelow
  have body := pairlis_body_execution prefixRep parameterCell argumentCell
    ((congrFun frame.registers .di).trans parameterWord)
    ((congrFun frame.registers .si).trans argumentWord)
    ((congrFun frame.registers .dx).trans environmentWord) environmentBound
    (frame.direction.trans forward) prefixCode prefixEntry room
    ((congrFun frame.registers .bx).trans bx)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    prefixLower prefixUpper prefixAtomic
  exact ⟨pairlis_iteration_append (pairlis_dispatch_steps loaded entry auxiliary) body.1,
    pairlis_body_post_transport frame body.2.1,body.2.2⟩

/-- Every actual twenty-five-step nonempty iteration is one of the admitted
TEST AF variants and satisfies the full semantic/caller post. No desired result
or flag value is an instruction premise. -/
theorem pairlis_iteration_actual_refines {semantic : AssemblyLisp.EvalState} {st out : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4)
    (actual : ArchitectureCore.Steps 25 st out) :
    ∃ auxiliary, out = pairlisIteration auxiliary st ∧
      PairlisIterationPost semantic st out p q ps qs environment := by
  obtain ⟨middle,sourcePrefix,suffix⟩ := pairlis_architecture_split (n := 2) (m := 23) actual
  obtain ⟨auxiliary,same⟩ := pairlis_dispatch_actual loaded entry sourcePrefix
  subst middle
  have refinement := pairlis_iteration_execution rep parameterCell argumentCell parameterWord
    argumentWord environmentWord environmentBound forward loaded entry room bx cs ss lower upper atomicBelow auxiliary
  have sameOutput := refinement.2.2 out suffix
  refine ⟨auxiliary,sameOutput,?_⟩
  rw [sameOutput]
  exact refinement.2.1

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_control_eval_memory
#print axioms SectorLisp.X86.pairlis_parameter_word_nonzero
#print axioms SectorLisp.X86.pairlis_nonempty_dispatch_ip
#print axioms SectorLisp.X86.pairlis_body_post_transport
#print axioms SectorLisp.X86.pairlis_iteration_execution
#print axioms SectorLisp.X86.pairlis_iteration_actual_refines
