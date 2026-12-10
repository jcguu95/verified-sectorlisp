import SectorLisp.X86.InternSave
import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

theorem intern_save_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) : EvalMemoryRep semantic (internSave st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  refine ⟨pairlis_push_heap rep.heap layout (.reg .cx) 1,?_,rep.cache⟩
  apply atomic_fields_frame (after := internSave st) rep.atomic rep.heap.ds rfl
  · intro symbol car cdr found distance inside
    have symbolBound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat = 31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact intern_save_byte_frame ss lower upper (Or.inl (by rw [point]; omega))
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- Every scratch byte, including NUL, must lie outside the actual saved-word
interval. Scratch offsets use all16bits and may lie above the low stack. -/
theorem intern_save_token {st : State} {scratch : Nat} {token : List Byte}
    (rep : ScratchTokenRep st scratch token) (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch) :
    ScratchTokenRep (internSave st) scratch token := by
  have byteFrame : ∀ i, i ≤ token.length →
      (internSave st).memory (physical ((internSave st).segments .ds) (BitVec.ofNat 16 (scratch+i))) =
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))) := by
    intro i inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat = 31744+scratch+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bound := rep.bound
      omega
    rw [(intern_save_registers st).2.2.1]
    apply intern_save_byte_frame ss lower upper
    rcases separate with below | above
    · exact Or.inl (by rw [point]; omega)
    · exact Or.inr (by rw [point]; omega)
  exact ⟨rep.bound,rep.nonzero,fun i inside => (byteFrame i (by omega)).trans (rep.bytes i inside),
    (byteFrame token.length (Nat.le_refl _)).trans rep.terminator⟩

/-- Unlike a names-only frame, this retains the actual empty frontier byte;
therefore the frontier itself must be strictly below the saved stack slot. -/
theorem intern_save_symbol_scan {st : State} {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep st 0 records finish) (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : finish < (st.regs .sp).toNat-2) : SymbolScanRep (internSave st) 0 records finish := by
  have byteFrame : ∀ offset, offset ≤ finish →
      (internSave st).memory (physical ((internSave st).segments .ds) (BitVec.ofNat 16 offset)) =
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset)) := by
    intro offset inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat = 31744+offset := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bound := rep.bounded
      omega
    rw [(intern_save_registers st).2.2.1]
    exact intern_save_byte_frame ss lower upper (Or.inl (by rw [point]; omega))
  refine ⟨rep.chain,?_,(byteFrame finish (Nat.le_refl _)).trans rep.terminal,rep.bounded⟩
  intro offset name member
  have represented := rep.names offset name member
  have bounds := symbol_scan_record_bounds rep.chain member
  refine ⟨symbolName_frame represented.1 ?_,represented.2⟩
  intro i inside
  exact byteFrame (offset+i) (by omega)

structure InternSavePost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 190
  stack : out.regs .sp = before.regs .sp-2
  savedPointer : loadWord out .ss (out.regs .sp) = BitVec.ofNat 16 scratch
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  scratchStart : (out.regs .cx).toNat = scratch
  scratchFinish : (out.regs .di).toNat = scratch+token.length
  registers : ∀ reg, reg ≠ .sp → out.regs reg = before.regs reg
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- Real PUSH189 establishes the typed token-pointer slot, original caller,
heap/cache/atomic representation and both token/table byte domains. All these
facts are derived from the actual write and input RAM/layout resources. -/
theorem intern_save_represented_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish)
    (scratchStart : (st.regs .cx).toNat = scratch) (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 189)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < (st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch)
    (tableSeparate : finish < (st.regs .sp).toNat-2) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (internSave st) ∧ BiosExecution 1 st (internSave st) world world [] ∧
      InternSavePost semantic st (internSave st) scratch token records finish ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual → InternSavePost semantic st actual scratch token records finish) := by
  have run := intern_save_execution rep.heap code entry cs ss lower upper world
  have frame := intern_save_registers st
  have pointerWord : st.regs .cx = BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .cx).isLt
    simp only [BitVec.toNat_ofNat,scratchStart]
    omega
  have post : InternSavePost semantic st (internSave st) scratch token records finish :=
    ⟨intern_save_eval_memory rep cs ss lower upper atomicBelow,run.2.2.2.1,run.2.2.2.2.1,
      frame.1,(intern_save_word st).trans pointerWord,intern_save_token tokenRep rep.heap.ds ss lower upper tokenSeparate,
      intern_save_symbol_scan scanRep rep.heap.ds ss lower upper tableSeparate,
      (congrArg BitVec.toNat (frame.2.1 .cx (by decide))).trans scratchStart,
      (congrArg BitVec.toNat (frame.2.1 .di (by decide))).trans scratchFinish,
      frame.2.1,frame.2.2.1,frame.2.2.2,
      fun offset above bounded => intern_save_caller_word ss lower upper above bounded⟩
  exact ⟨run.1,run.2.1,post,fun actual observed => by rw [run.2.2.2.2.2 actual observed]; exact post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_save_eval_memory
#print axioms SectorLisp.X86.intern_save_token
#print axioms SectorLisp.X86.intern_save_symbol_scan
#print axioms SectorLisp.X86.intern_save_represented_execution
