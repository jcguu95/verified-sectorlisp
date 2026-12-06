import SectorLisp.X86.ResolvePrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem resolve_word_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bounded := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Every original caller word is above both actual resolver stores. -/
theorem resolve_call_caller_word {st : State} (entry : st.ip = 329)
    (ss : st.segments .ss = 0x7c0) (lower : 516 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (resolveCall st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := resolve_call_byte_frame entry ss lower upper
    (p := physical (st.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := resolve_call_byte_frame entry ss lower upper
    (p := physical (st.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(resolve_call_registers st).2.2.1,first,second]

/-- The actual two writes preserve all current heap/atomic/cache data under
the stated stack separation. Atomic child validity is retained separately
from byte-address separation; no post-state representation is an input. -/
theorem resolve_call_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 329)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) : EvalMemoryRep semantic (resolveCall st) := by
  have actual := resolve_call_execution rep.heap loaded entry cs ss lower upper
  have frame := resolve_call_registers st
  refine ⟨actual.2.2.1,?_,(frame.2.1 .bp (by decide)).trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun frame.2.2.1 .ds)
  · intro symbol car cdr found distance inside
    have symbolBound := (rep.atomic symbol car cdr found).1
    have floor := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact resolve_call_byte_frame entry ss lower upper (Or.inl (by rw [point]; omega))
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

structure ResolveAssocPre (semantic : AssemblyLisp.EvalState) (before entry : State)
    (key arguments environment : Ptr) : Prop where
  representation : EvalMemoryRep semantic entry
  code : RuntimeCodeLoaded entry
  ip : entry.ip = 374
  keyWord : entry.regs .ax = encodePtr key
  keyBound : PtrInHeap semantic.data.next key
  environmentWord : entry.regs .dx = encodePtr environment
  argumentsBound : PtrInHeap semantic.data.next arguments
  stack : entry.regs .sp = before.regs .sp-2-2
  savedArguments : loadWord entry .ss (entry.regs .sp+2) = encodePtr arguments
  returnWord : loadWord entry .ss (entry.regs .sp) = 333
  bx : entry.regs .bx = before.regs .bx
  segments : entry.segments = before.segments
  direction : entry.flags.direction = before.flags.direction
  interrupt : entry.flags.interrupt = before.flags.interrupt
  trap : entry.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord entry .ss offset = loadWord before .ss offset

/-- Real PUSH/CALL yields the complete typed Assoc convention and saved
argument/caller frame. The lookup result, recursive Apply and desired machine
return state are not assumed; they remain subsequent execution obligations. -/
theorem resolve_assoc_entry_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {key arguments environment : Ptr} (rep : EvalMemoryRep semantic st)
    (keyWord : st.regs .ax = encodePtr key) (keyBound : PtrInHeap semantic.data.next key)
    (argumentWord : st.regs .si = encodePtr arguments) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 329)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ArchitectureCore.Steps 2 st (resolveCall st) ∧
      ResolveAssocPre semantic st (resolveCall st) key arguments environment ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual →
        ResolveAssocPre semantic st actual key arguments environment) := by
  have actual := resolve_call_execution rep.heap loaded entry cs ss lower upper
  have frame := resolve_call_registers st
  have represented := resolve_call_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have saved : loadWord (resolveCall st) .ss ((resolveCall st).regs .sp+2) = encodePtr arguments := by
    rw [frame.1,resolve_word_cancel]
    exact (resolve_call_saved_arguments entry ss lower upper).trans argumentWord
  have post : ResolveAssocPre semantic st (resolveCall st) key arguments environment :=
    ⟨represented,actual.2.2.2.1,actual.2.2.2.2.1,(frame.2.1 .ax (by decide)).trans keyWord,keyBound,
      (frame.2.1 .dx (by decide)).trans environmentWord,argumentBound,frame.1,saved,
      resolve_call_return_word entry,frame.2.1 .bx (by decide),frame.2.2.1,
      congrArg (fun flags => flags.direction) frame.2.2.2,
      congrArg (fun flags => flags.interrupt) frame.2.2.2,
      congrArg (fun flags => flags.trap) frame.2.2.2,
      fun offset above bounded => resolve_call_caller_word entry ss lower upper above bounded⟩
  exact ⟨actual.2.1,post,fun output observed => by rw [actual.2.2.2.2.2 output observed]; exact post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_call_caller_word
#print axioms SectorLisp.X86.resolve_call_eval_memory
#print axioms SectorLisp.X86.resolve_assoc_entry_execution
