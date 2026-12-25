import SectorLisp.X86.PairlisRefinement
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem pairlis_bios_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

private theorem pairlis_bios_control_code {before after : State} (loaded : RuntimeCodeLoaded before)
    (frame : PairlisControlFrame before after) : RuntimeCodeLoaded after := by
  intro i bound
  simpa [frame.memory,frame.segments] using loaded i bound

/-- Actual TEST/JZ prefix, including every admitted TEST AF choice. -/
theorem pairlis_dispatch_runtime {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (auxiliary : Bool) : RuntimeCore.Steps 2 st (pairlisDispatch auxiliary st) := by
  have code : RuntimeCodeLoaded (pairlisTest auxiliary st) := loaded
  exact .succ ⟨auxiliary,pairlis_site_step loaded .test entry auxiliary⟩
    (.succ ⟨false,pairlis_site_step code .empty (pairlis_test_ip auxiliary entry) false⟩ (.zero _))

/-- Actual XCHG/POP/short JMP loop tail is CPU-only. -/
theorem pairlis_tail_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 363) :
    RuntimeCore.Steps 3 st (pairlisTail3 st) := by
  have firstCode : RuntimeCodeLoaded (pairlisTail1 st) := loaded
  have secondCode : RuntimeCodeLoaded (pairlisTail2 st) := firstCode
  have ips : (pairlisTail1 st).ip = 364 ∧ (pairlisTail2 st).ip = 365 := by
    pairlis_tail_simp
    rw [entry]
    decide
  exact .succ ⟨false,pairlis_site_step loaded .newEnvironment entry false⟩
    (.succ ⟨false,pairlis_site_step firstCode .restoreTail ips.1 false⟩
      (.succ ⟨false,pairlis_site_step secondCode .repeat ips.2 false⟩ (.zero _)))

/-- Two real Cons executions and the loop tail supply all23 CPU steps. -/
theorem pairlis_body_runtime {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    RuntimeCore.Steps 23 st (pairlisBody st) := by
  have first := pairlis_first_execution rep parameterCell argumentCell parameterWord argumentWord
    forward loaded entry (by omega) bx cs ss lower upper atomicBelow
  have firstPost := first.2.2.1
  have firstStack : ((pairlisFirst st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [firstPost.stack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have bindingBound : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next (.cell semantic.data.next) := by
    change semantic.data.next < semantic.data.next+1
    omega
  have environmentBound' : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next environment :=
    ptrInHeap_mono (by change semantic.data.next ≤ semantic.data.next+1; omega) environmentBound
  have firstRoom : (AssemblyLisp.alloc semantic p q).data.next+1 < 8192 := by
    change semantic.data.next+1+1 < 8192
    omega
  have firstLower : 514 ≤ ((pairlisFirst st).regs .sp).toNat := by rw [firstStack]; omega
  have firstUpper : ((pairlisFirst st).regs .sp).toNat+1 < 32768 := by rw [firstStack]; omega
  have firstAtomic : ∀ symbol car cdr,
      (AssemblyLisp.alloc semantic p q).atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisFirst st).regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have below := atomicBelow symbol car cdr defined
    rw [firstStack]
    omega
  have second := pairlis_second_cons_execution firstPost.representation firstPost.binding
    (firstPost.environment.trans environmentWord) bindingBound environmentBound'
    firstPost.code firstPost.returned firstRoom (firstPost.bx.trans bx)
    ((congrFun firstPost.segments .cs).trans cs) ((congrFun firstPost.segments .ss).trans ss)
    firstLower firstUpper firstAtomic
  have secondPost := second.2.2.1
  have tailRun := pairlis_tail_runtime secondPost.code secondPost.returned
  exact pairlis_bios_runtime_append
    (pairlis_bios_runtime_append (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift first.1))
      (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift second.1))) tailRun

/-- One real binding iteration preserves the external world and emits no events. -/
theorem pairlis_iteration_bios {semantic : AssemblyLisp.EvalState} {st : State}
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
    BiosExecution 25 st (pairlisIteration auxiliary st) semantic.world semantic.world [] ∧
      PairlisIterationPost semantic st (pairlisIteration auxiliary st) p q ps qs environment := by
  have nonzero := pairlis_parameter_word_nonzero rep.heap parameterCell parameterWord
  have frame := pairlis_dispatch_frame auxiliary st
  have prefixRep := pairlis_control_eval_memory rep frame
  have prefixCode := pairlis_bios_control_code loaded frame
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
  have body := pairlis_body_runtime prefixRep parameterCell argumentCell
    ((congrFun frame.registers .di).trans parameterWord)
    ((congrFun frame.registers .si).trans argumentWord)
    ((congrFun frame.registers .dx).trans environmentWord) environmentBound
    (frame.direction.trans forward) prefixCode prefixEntry room
    ((congrFun frame.registers .bx).trans bx)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    prefixLower prefixUpper prefixAtomic

  have bios := bios_execution_base_steps
    (pairlis_bios_runtime_append (pairlis_dispatch_runtime loaded entry auxiliary) body) semantic.world
  have known := pairlis_iteration_execution rep parameterCell argumentCell parameterWord argumentWord
    environmentWord environmentBound forward loaded entry room bx cs ss lower upper atomicBelow auxiliary
  exact ⟨bios,known.2.1⟩

/-- Induction on the existing finite Pairlis derivation supplies the complete
real BIOS execution and original terminal post. World preservation derives
from the actual CPU traces, with no extra instruction-coverage premise. -/
theorem pairlis_count_bios_refines {data finalData : Lisp.State}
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
      BiosExecution (AssemblyLisp.pairlisInstructionCount rounds) machine out semantic.world semantic.world [] ∧
      PairlisRunPost semantic machine out finalData result := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  induction run with
  | nil data arguments environment =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
    have empty : machine.regs .di = 0 := by simpa [encodePtr] using parameterWord
    have bios := bios_execution_base_steps (pairlis_dispatch_runtime loaded entry false) semantic.world
    have post := pairlis_nil_run_post same rep loaded entry empty environmentWord environmentBound false
    exact ⟨pairlisDispatch false machine,bios,post⟩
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
          BiosExecution (AssemblyLisp.pairlisInstructionCount rounds) middle out semantic.world semantic.world [] ∧
          PairlisRunPost nextSemantic middle out finalData result := by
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
    have iteration := pairlis_iteration_bios rep inputParameters inputArguments parameterWord
      argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss lower upper atomicBelow false
    obtain ⟨out,suffix,suffixPost⟩ := continueRun (pairlisIteration false machine) iteration.2
    have combined : BiosExecution (AssemblyLisp.pairlisInstructionCount (rounds+1)) machine out
        semantic.world semantic.world [] := by
      rw [AssemblyLisp.pairlis_instruction_count_succ]
      simpa only [List.nil_append] using bios_execution_append iteration.1 suffix
    exact ⟨out,combined,pairlis_run_post_transport iteration.2 suffixPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_dispatch_runtime
#print axioms SectorLisp.X86.pairlis_tail_runtime
#print axioms SectorLisp.X86.pairlis_body_runtime
#print axioms SectorLisp.X86.pairlis_iteration_bios
#print axioms SectorLisp.X86.pairlis_count_bios_refines
