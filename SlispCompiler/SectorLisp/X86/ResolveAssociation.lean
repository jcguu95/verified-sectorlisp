import SectorLisp.X86.ResolveFrames
import SectorLisp.X86.AssocUniformBudget
import SectorLisp.X86.ApplyProcedurePost
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem resolve_full_append {n m : Nat} {before middle out : State}
    (first : FullCore.Steps n before middle) (second : FullCore.Steps m middle out) :
    FullCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FullCore.Steps.succ action (ih second)

private theorem resolve_word_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

private theorem resolve_word_decrement (word : Word) (lower : 2 ≤ word.toNat) :
    (word-2).toNat = word.toNat-2 := word_decrement_toNat word 2 lower

def resolveRestore (st : State) := execute (.pop .si) 1 st

structure ResolveApplyEntryPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (function arguments environment : Ptr) : Prop where
  frame : ApplyTailFrame semantic semantic before out
  entry : out.ip = 334
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  argumentWord : out.regs .si = encodePtr arguments
  argumentBound : PtrInHeap semantic.data.next arguments
  environmentWord : out.regs .dx = encodePtr environment

/-- The complete actual .resolv329 path uses real PUSH/CALL, the proved finite
Assoc trace and POP SI333 to re-enter Apply334 with the looked-up function and
original argument/environment words. The exact4*misses+11 budget derives from
the counted logical lookup, independent of any machine output premise.
All admitted paths retain the caller/heap/atomic/cache frame and BIOS world.
Recursive Apply at334 and initial builtin dispatch remain separate obligations. -/
theorem resolve_association_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {key arguments environment function : Ptr} {misses : Nat}
    (lookup : AssemblyLisp.AssocCount semantic.data.heap key environment function misses)
    (rep : EvalMemoryRep semantic st)
    (keyWord : st.regs .ax = encodePtr key) (keyBound : PtrInHeap semantic.data.next key)
    (argumentWord : st.regs .si = encodePtr arguments) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 329)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps (4*misses+11) st out ∧
      BiosExecution (4*misses+11) st out world world [] ∧
      ResolveApplyEntryPost semantic st out function arguments environment ∧
      (∀ actual, ArchitectureCore.Steps (4*misses+11) st actual →
        BiosExecution (4*misses+11) st actual world world [] ∧
          ResolveApplyEntryPost semantic st actual function arguments environment) := by
  have setup := resolve_assoc_entry_execution rep keyWord keyBound argumentWord argumentBound environmentWord
    loaded entry cs ss lower upper atomicBelow
  have realPrefix := resolve_call_execution rep.heap loaded entry cs ss lower upper
  let called := resolveCall st
  have pre : ResolveAssocPre semantic st called key arguments environment := setup.2.1
  have first := resolve_word_decrement (st.regs .sp) (by omega)
  have second := resolve_word_decrement (st.regs .sp-2) (by rw [first]; omega)
  have calledNat : (called.regs .sp).toNat = (st.regs .sp).toNat-4 := by rw [pre.stack,second,first]; omega
  obtain ⟨returned,assocRun,assocPost⟩ := assoc_count_refines lookup pre.representation.heap pre.code pre.ip
    pre.keyBound pre.keyWord pre.environmentWord (pre.bx.trans bx)
    (by rw [pre.segments]; exact es) (pre.direction.trans forward)
    ((congrFun pre.segments .cs).trans cs) ((congrFun pre.segments .ss).trans ss)
    (by rw [calledNat]; omega) (by rw [calledNat]; omega)
  have returnedRep := eval_memory_assoc pre.representation assocPost
  have returnedCode : RuntimeCodeLoaded returned := by
    intro i inside
    simpa [assocPost.memory,assocPost.segments] using pre.code i inside
  have returnedIp : returned.ip = 333 := assocPost.returned.trans pre.returnWord
  have popStep : FullCore.step returned = some (resolveRestore returned) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .si)) (length := 1)
      returnedCode 333 1 returnedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  let out := resolveRestore returned
  have outRep : EvalMemoryRep semantic out := by
    refine ⟨?_,returnedRep.atomic,returnedRep.cache⟩
    exact ⟨returnedRep.heap.ds,returnedRep.heap.capacity,returnedRep.heap.frontier,
      returnedRep.heap.domain,returnedRep.heap.children,returnedRep.heap.encoded⟩
  have outCode : RuntimeCodeLoaded out := returnedCode
  have outStack : out.regs .sp = st.regs .sp := by
    change returned.regs .sp+2 = st.regs .sp
    rw [assocPost.stack,pre.stack]
    simp only [← BitVec.add_assoc,resolve_word_cancel]
  have outArgument : out.regs .si = encodePtr arguments := by
    change loadWord returned .ss (returned.regs .sp) = encodePtr arguments
    rw [assocPost.stack]
    unfold loadWord
    rw [assocPost.memory,assocPost.segments]
    exact pre.savedArguments
  have frame : ApplyTailFrame semantic semantic st out := by
    refine ⟨outRep,outCode,outStack,
      (assocPost.registers .bx (by decide) (by decide) (by decide) (by decide)).trans pre.bx,
      assocPost.segments.trans pre.segments,assocPost.direction.trans pre.direction,
      assocPost.interrupt.trans pre.interrupt,assocPost.trap.trans pre.trap,?_,Nat.le_refl _,?_⟩
    · intro offset above bounded
      change loadWord returned .ss offset = loadWord st .ss offset
      unfold loadWord
      rw [assocPost.memory,assocPost.segments]
      exact pre.callerWords offset above bounded
    · intro address old
      rfl
  have outIp : out.ip = 334 := by change returned.ip+1=334; rw [returnedIp]; rfl
  have post : ResolveApplyEntryPost semantic st out function arguments environment :=
    ⟨frame,outIp,assocPost.resultWord,assocPost.resultBound,outArgument,pre.argumentsBound,
      (assocPost.registers .dx (by decide) (by decide) (by decide) (by decide)).trans pre.environmentWord⟩
  have full : FullCore.Steps (4*misses+11) st out := by
    have joined := resolve_full_append (resolve_full_append realPrefix.1 assocRun) (.succ popStep (.zero _))
    simpa only [show (2+(4*misses+8))+1=4*misses+11 from by omega] using joined
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  exact ⟨out,ArchitectureCore.base_steps_lift cpu,bios,post,fun actual observed => by
    rw [ArchitectureCore.full_trace_exact full observed]
    exact ⟨bios,post⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_association_execution
