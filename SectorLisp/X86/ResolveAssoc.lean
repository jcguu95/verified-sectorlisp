import SectorLisp.X86.ResolveReturn
import SectorLisp.X86.AssocRefinement
import SectorLisp.X86.BuiltinApplyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem resolve_word_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

private theorem resolve_architecture_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

/-- Both bytes of every original caller word survive the real PUSH/CALL
setup, independently of the contents of the saved arguments. -/
theorem resolve_prep_caller_word {st : State} (entry : st.ip = 329)
    (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (resolvePrep2 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := resolve_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := resolve_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(resolve_prep_frame st).2.2.1,first,second]

structure ResolveAssocPost (semantic : AssemblyLisp.EvalState) (before out : State) (function : Ptr) : Prop where
  tail : ApplyTailFrame semantic semantic before out
  entry : out.ip = 334
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  arguments : out.regs .si = before.regs .si
  environment : out.regs .dx = before.regs .dx
  memory : out.memory = (resolvePrep2 before).memory

/-- A finite semantic Assoc derivation is realized by its actual lookup
instructions. Its read-only frame protects the saved SI and return333, after
which the real POP restores the original arguments and original caller SP.
The subsequent Apply result is not assumed by this entry theorem. -/
theorem resolve_assoc_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {symbol : Nat} {environment function : Ptr}
    (run : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment function)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 329)
    (bounded : symbol < 32768) (word : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ∃ (out : State) (count : Nat), ArchitectureCore.Steps (2+count+1) st out ∧
      ResolveAssocPost semantic st out function ∧
      (∀ actual, ArchitectureCore.Steps (2+count+1) st actual → actual=out) := by
  have setup := resolve_prep_execution rep.heap loaded entry cs ss lower upper
  have setupRep := resolve_prep_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have frame := resolve_prep_frame st
  have firstNat := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have secondNat := word_decrement_toNat (st.regs .sp-2) 2 (by rw [firstNat]; omega)
  have calledNat : ((resolvePrep2 st).regs .sp).toNat = (st.regs .sp).toNat-4 := by
    rw [frame.1,secondNat,firstNat]
    omega
  have keyBound : PtrInHeap semantic.data.next (.atom symbol) := bounded
  obtain ⟨middle,count,lookupTrace,middleRep,lookupPost,lookupExact⟩ := eval_assoc_execution run
    setupRep setup.2.2.2.1 setup.2.2.2.2.1 keyBound
    ((frame.2.1 .ax (by decide)).trans word) ((frame.2.1 .dx (by decide)).trans environmentWord)
    ((frame.2.1 .bx (by decide)).trans bx)
    (by rw [frame.2.2.1]; exact es)
    (by rw [frame.2.2.2]; exact forward)
    ((congrFun frame.2.2.1 .cs).trans cs) ((congrFun frame.2.2.1 .ss).trans ss)
    (by rw [calledNat]; omega) (by rw [calledNat]; omega)
  have middleEntry : middle.ip = 333 := lookupPost.returned.trans (resolve_prep_return entry)
  have middleStack : middle.regs .sp = st.regs .sp-2 := by
    rw [lookupPost.stack,frame.1]
    exact resolve_word_sub_add _ _
  have middleCode : RuntimeCodeLoaded middle := by
    intro i bound
    simpa only [lookupPost.memory,lookupPost.segments] using setup.2.2.2.1 i bound
  have restored := resolve_restore_steps middleCode middleEntry
  have restoredFrame := resolve_restore_frame middle
  have restoredRep := resolve_restore_eval_memory middleRep
  have finalSegments : (resolveReturnRestore middle).segments = st.segments :=
    restoredFrame.segments.trans (lookupPost.segments.trans frame.2.2.1)
  have finalStack : (resolveReturnRestore middle).regs .sp = st.regs .sp := by
    rw [restoredFrame.stack,middleStack]
    exact resolve_word_sub_add _ _
  have saved : loadWord middle .ss (middle.regs .sp) = st.regs .si := by
    rw [middleStack]
    have same : loadWord middle .ss (st.regs .sp-2) =
        loadWord (resolvePrep2 st) .ss (st.regs .sp-2) := by
      unfold loadWord
      rw [lookupPost.memory,lookupPost.segments]
    exact same.trans (resolve_prep_saved_arguments entry ss lower upper)
  have outputFrame : ApplyTailFrame semantic semantic st (resolveReturnRestore middle) := by
    refine ⟨restoredRep,restored.2.2.1,finalStack,?_,finalSegments,?_,?_,?_,?_,Nat.le_refl _,?_⟩
    · exact (restoredFrame.registers .bx (by decide) (by decide)).trans
        ((lookupPost.registers .bx (by decide) (by decide) (by decide) (by decide)).trans
          (frame.2.1 .bx (by decide)))
    · rw [restoredFrame.flags,lookupPost.direction,frame.2.2.2]
    · rw [restoredFrame.flags,lookupPost.interrupt,frame.2.2.2]
    · rw [restoredFrame.flags,lookupPost.trap,frame.2.2.2]
    · intro offset above below
      have same : loadWord (resolveReturnRestore middle) .ss offset = loadWord (resolvePrep2 st) .ss offset := by
        unfold loadWord
        rw [restoredFrame.memory,restoredFrame.segments,lookupPost.memory,lookupPost.segments]
      exact same.trans (resolve_prep_caller_word entry ss lower upper above below)
    · intro address old
      rfl
  have post : ResolveAssocPost semantic st (resolveReturnRestore middle) function :=
    ⟨outputFrame,restored.2.1,
      (restoredFrame.registers .ax (by decide) (by decide)).trans lookupPost.resultWord,
      lookupPost.resultBound,restoredFrame.arguments.trans saved,
      (restoredFrame.registers .dx (by decide) (by decide)).trans
        ((lookupPost.registers .dx (by decide) (by decide) (by decide) (by decide)).trans
          (frame.2.1 .dx (by decide))),restoredFrame.memory.trans lookupPost.memory⟩
  have trace := resolve_architecture_append (resolve_architecture_append setup.2.1 lookupTrace) restored.1
  refine ⟨resolveReturnRestore middle,count,trace,post,?_⟩
  intro actual observed
  obtain ⟨afterSetup,observedSetup,observedTail⟩ := pairlis_architecture_split
    (n := 2) (m := count+1) (by simpa only [Nat.add_assoc] using observed)
  have setupSame := setup.2.2.2.2.2 afterSetup observedSetup
  cases setupSame
  obtain ⟨afterLookup,observedLookup,observedRestore⟩ := pairlis_architecture_split
    (n := count) (m := 1) observedTail
  have lookupSame := lookupExact afterLookup observedLookup
  cases lookupSame
  exact restored.2.2.2 actual observedRestore

/-- Only a genuine subsequent Apply post supplies the resolved function's
result. The already established entry frame transports its caller contract. -/
theorem resolve_assoc_apply_post {input output : AssemblyLisp.EvalState} {before entry out : State}
    {function result : Ptr} (setup : ResolveAssocPost input before entry function)
    (callee : ApplyProcedurePost input output entry out result)
    (upper : (before.regs .sp).toNat+1 < 32768) : ApplyProcedurePost input output before out result :=
  apply_tail_apply_post_compose setup.tail callee upper

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_prep_caller_word
#print axioms SectorLisp.X86.resolve_assoc_execution
#print axioms SectorLisp.X86.resolve_assoc_apply_post
