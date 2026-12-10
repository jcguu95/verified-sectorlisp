import SectorLisp.PairlisBudget
import SectorLisp.X86.PairlisIteration

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Pairlis changes only the Lisp allocation state; its atomic view, raw cache
and external BIOS world remain those of the input evaluator state. -/
def pairlisFinalState (semantic : AssemblyLisp.EvalState) (data : Lisp.State) :=
  {semantic with data := data}

private theorem pairlis_final_same {semantic : AssemblyLisp.EvalState} {data : Lisp.State}
    (same : semantic.data = data) : pairlisFinalState semantic data = semantic := by
  rw [← same]
  cases semantic
  rfl

private theorem pairlis_final_binding (semantic : AssemblyLisp.EvalState)
    (p q environment : Ptr) (data : Lisp.State) :
    pairlisFinalState (pairlisBindingState semantic p q environment) data =
      pairlisFinalState semantic data := rfl

structure PairlisRunPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (data : Lisp.State) (result : Ptr) : Prop where
  representation : EvalMemoryRep (pairlisFinalState semantic data) out
  code : RuntimeCodeLoaded out
  continuation : out.ip = 404
  resultWord : out.regs .dx = encodePtr result
  resultBound : PtrInHeap data.next result
  parameters : out.regs .di = 0
  stack : out.regs .sp = before.regs .sp
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset

private theorem pairlis_run_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

/-- The complete suffix post transports across one actual binding iteration,
retaining the original atomic/cache/world observations and every caller word. -/
theorem pairlis_run_post_transport {semantic : AssemblyLisp.EvalState} {before middle out : State}
    {p q ps qs environment result : Ptr} {data : Lisp.State}
    (sourcePrefix : PairlisIterationPost semantic before middle p q ps qs environment)
    (post : PairlisRunPost (pairlisBindingState semantic p q environment) middle out data result) :
    PairlisRunPost semantic before out data result := by
  refine ⟨?_,post.code,post.continuation,post.resultWord,post.resultBound,post.parameters,
    post.stack.trans sourcePrefix.stack,post.bx.trans sourcePrefix.bx,post.segments.trans sourcePrefix.segments,
    post.direction.trans sourcePrefix.direction,post.interrupt.trans sourcePrefix.interrupt,
    post.trap.trans sourcePrefix.trap,?_⟩
  · simpa only [pairlis_final_binding] using post.representation
  · intro offset above bounded
    have middleAbove : (middle.regs .sp).toNat ≤ offset.toNat := by rw [sourcePrefix.stack]; exact above
    exact (post.callerWords offset middleAbove bounded).trans (sourcePrefix.callerWords offset above bounded)

/-- The final real TEST/JZ is read-only, preserves the full input evaluator
representation and selects .EvCadr at 404 from the actual zero parameter word. -/
theorem pairlis_nil_run_post {semantic : AssemblyLisp.EvalState} {machine : State} {data : Lisp.State}
    {environment : Ptr} (same : semantic.data = data) (rep : EvalMemoryRep semantic machine)
    (loaded : RuntimeCodeLoaded machine) (entry : machine.ip = 344)
    (empty : machine.regs .di = 0) (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment) (auxiliary : Bool) :
    PairlisRunPost semantic machine (pairlisDispatch auxiliary machine) data environment := by
  have frame := pairlis_dispatch_frame auxiliary machine
  have representation := pairlis_control_eval_memory rep frame
  have code : RuntimeCodeLoaded (pairlisDispatch auxiliary machine) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have continuation : (pairlisDispatch auxiliary machine).ip = 404 := by
    rw [pairlis_dispatch_ip auxiliary entry,(pairlis_test_zero auxiliary machine).mpr empty]
    rfl
  refine ⟨?_,code,continuation,(congrFun frame.registers .dx).trans environmentWord,
    ?_,(congrFun frame.registers .di).trans empty,congrFun frame.registers .sp,
    congrFun frame.registers .bx,frame.segments,frame.direction,frame.interrupt,frame.trap,?_⟩
  · rw [pairlis_final_same same]
    exact representation
  · simpa only [same] using environmentBound
  · intro offset _ _
    unfold loadWord
    rw [frame.memory,frame.segments]

/-- Every original counted Pairlis derivation has an actual fixed-byte run of
25*rounds+2 instructions. Input space is the allocation budget, not an assumed
machine post. All executions of that same length satisfy the full terminal
post, even when every TEST chooses a different admitted AF. -/
theorem pairlis_count_machine_refines {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyLisp.EvalState) (same : semantic.data = data) {machine : State}
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di = encodePtr parameters)
    (argumentWord : machine.regs .si = encodePtr arguments)
    (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction = false) (loaded : RuntimeCodeLoaded machine)
    (entry : machine.ip = 344) (space : data.next+2*rounds < 8192) (bx : machine.regs .bx = 2)
    (cs : machine.segments .cs = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 516 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (machine.regs .sp).toNat-4) :
    ∃ out : State,
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic machine out finalData result ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine actual →
        PairlisRunPost semantic machine actual finalData result) := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  induction run with
  | nil data arguments environment =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
    have empty : machine.regs .di = 0 := by simpa [encodePtr] using parameterWord
    have trace := pairlis_dispatch_steps loaded entry false
    have post := pairlis_nil_run_post same rep loaded entry empty environmentWord environmentBound false
    refine ⟨pairlisDispatch false machine,trace,post,?_⟩
    intro actual observed
    obtain ⟨auxiliary,equal⟩ := pairlis_dispatch_actual loaded entry observed
    subst actual
    exact pairlis_nil_run_post same rep loaded entry empty environmentWord environmentBound auxiliary
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
    have inputParameters : Lisp.fetch semantic.data.heap parameters = some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.data.heap arguments = some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentRoom : semantic.data.next+2 < 8192 := by rw [same]; omega
    let nextSemantic := pairlisBindingState semantic p q environment
    have nextSame : nextSemantic.data =
        Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.data p q) (.cell semantic.data.next) environment = _
      rw [same]
    have nextBound : PtrInHeap nextSemantic.data.next (.cell (data.next+1)) := by
      rw [nextSame]
      change data.next+1 < data.next+2
      omega
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds < 8192 := by
      change data.next+2+2*rounds < 8192
      omega
    have continueRun : ∀ middle : State,
        PairlisIterationPost semantic machine middle p q ps qs environment →
        ∃ out : State,
          ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) middle out ∧
          PairlisRunPost nextSemantic middle out finalData result ∧
          (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) middle actual →
            PairlisRunPost nextSemantic middle actual finalData result) := by
      intro middle sourcePrefix
      have nextEnvironmentWord : middle.regs .dx = encodePtr (.cell (data.next+1)) := by
        simpa only [same] using sourcePrefix.newEnvironment
      have nextLower : 516 ≤ (middle.regs .sp).toNat := by rw [sourcePrefix.stack]; exact lower
      have nextUpper : (middle.regs .sp).toNat+1 < 32768 := by rw [sourcePrefix.stack]; exact upper
      have nextAtomic : ∀ symbol car cdr, nextSemantic.atomicFields symbol = some (car,cdr) →
          symbol+3 < (middle.regs .sp).toNat-4 := by
        intro symbol car cdr defined
        rw [sourcePrefix.stack]
        exact atomicBelow symbol car cdr defined
      exact ih (semantic := nextSemantic) (same := nextSame) (machine := middle) sourcePrefix.representation sourcePrefix.parameters sourcePrefix.arguments
        nextEnvironmentWord nextBound (sourcePrefix.direction.trans forward) sourcePrefix.code sourcePrefix.entry nextSpace
        (sourcePrefix.bx.trans bx) ((congrFun sourcePrefix.segments .cs).trans cs)
        ((congrFun sourcePrefix.segments .ss).trans ss) nextLower nextUpper nextAtomic
    have iteration := pairlis_iteration_execution rep inputParameters inputArguments parameterWord
      argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss lower upper atomicBelow false
    obtain ⟨out,suffix,suffixPost,allSuffix⟩ := continueRun (pairlisIteration false machine) iteration.2.1
    have combined : ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount (rounds+1)) machine out := by
      rw [AssemblyLisp.pairlis_instruction_count_succ]
      exact pairlis_run_append iteration.1 suffix
    refine ⟨out,combined,pairlis_run_post_transport iteration.2.1 suffixPost,?_⟩
    intro actual observed
    have normalized : ArchitectureCore.Steps (25+AssemblyLisp.pairlisInstructionCount rounds) machine actual := by
      simpa only [AssemblyLisp.pairlis_instruction_count_succ] using observed
    obtain ⟨middle,observedIteration,observedSuffix⟩ := pairlis_architecture_split (n := 25) (m := AssemblyLisp.pairlisInstructionCount rounds) normalized
    obtain ⟨auxiliary,equal,iterationPost⟩ := pairlis_iteration_actual_refines rep inputParameters inputArguments
      parameterWord argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss lower upper
      atomicBelow observedIteration
    obtain ⟨_,_,_,allActualSuffix⟩ := continueRun middle iterationPost
    exact pairlis_run_post_transport iterationPost (allActualSuffix actual observedSuffix)

/-- Original finite Pairlis semantics, not a replacement relation, is realized
by the exact assembly procedure and every admitted execution of its derived
budget. The semantic final frontier determines the total allocation capacity;
no actual output invariant is a premise. -/
theorem pairlis_semantics_machine_refines {semantic : AssemblyLisp.EvalState} {machine : State}
    {parameters arguments environment result : Ptr} {finalData : Lisp.State}
    (run : AssemblyLisp.Pairlis semantic.data parameters arguments environment finalData result)
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di = encodePtr parameters)
    (argumentWord : machine.regs .si = encodePtr arguments)
    (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction = false) (loaded : RuntimeCodeLoaded machine)
    (entry : machine.ip = 344) (capacity : finalData.next < 8192) (bx : machine.regs .bx = 2)
    (cs : machine.segments .cs = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 516 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (machine.regs .sp).toNat-4) :
    ∃ (rounds : Nat) (out : State),
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic machine out finalData result ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine actual →
        PairlisRunPost semantic machine actual finalData result) := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics run
  have space : semantic.data.next+2*rounds < 8192 := by
    rw [← AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  obtain ⟨out,trace,post,allActual⟩ := pairlis_count_machine_refines counted semantic rfl rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  exact ⟨rounds,out,trace,post,allActual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_run_post_transport
#print axioms SectorLisp.X86.pairlis_nil_run_post
#print axioms SectorLisp.X86.pairlis_count_machine_refines
#print axioms SectorLisp.X86.pairlis_semantics_machine_refines
