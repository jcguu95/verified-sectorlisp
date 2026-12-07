import SectorLisp.X86.GetListObjectPrelude
import SectorLisp.X86.InternTokenCompare

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- CALL295's real return save lies below the complete high scratch token.
Every byte and its terminating NUL survive; no token length is restricted
beyond the original represented 16-bit bound. -/
theorem get_list_object_call_token {st : State} {scratch : Nat} {token : List Byte}
    (rep : ScratchTokenRep st scratch token) (high : 32768≤scratch)
    (entry : st.ip=295) (ds : st.segments .ds=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768) :
    ScratchTokenRep (getListObjectCall st) scratch token := by
  have bytes : ∀ i : Nat, i≤token.length →
      (getListObjectCall st).memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i)))=
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))) := by
    intro i inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := rep.bound
      omega
    exact get_list_object_call_byte_frame entry ss lower upper (Or.inr (by rw [point]; omega))
  refine ⟨rep.bound,rep.nonzero,?_,?_⟩
  · intro i inside
    exact (bytes i (by omega)).trans (rep.bytes i inside)
  · exact (bytes token.length (Nat.le_refl _)).trans rep.terminator

/-- The actual CALL295 save preserves every original higher caller word. -/
theorem get_list_object_call_caller_word {before : State} (entry : before.ip=295)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) {offset : Word}
    (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord (getListObjectCall before) .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := get_list_object_call_byte_frame entry ss lower upper
    (point := physical (before.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := get_list_object_call_byte_frame entry ss lower upper
    (point := physical (before.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  change read16 (getListObjectCall before).memory (physical (before.segments .ss) offset)=
    read16 before.memory (physical (before.segments .ss) offset)
  unfold read16
  rw [first,second]

/-- Proven input resources for the actual185 GetObject continuation.
The pre-existing token is retained; this CALL does not perform another scan. -/
structure GetListObjectEntryPost (semantic : AssemblyLisp.EvalState) (before called : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) (world : BiosWorld) : Prop where
  steps : ArchitectureCore.Steps 1 before called
  bios : BiosExecution 1 before called world world []
  representation : EvalMemoryRep semantic called
  tokenRep : ScratchTokenRep called scratch token
  symbols : SymbolScanRep called 0 records finish
  code : RuntimeCodeLoaded called
  entry : called.ip=185
  stack : called.regs .sp=before.regs .sp-2
  stackNat : (called.regs .sp).toNat=(before.regs .sp).toNat-2
  caller : loadWord called .ss (called.regs .sp)=298
  registers : ∀ reg, reg≠.sp → called.regs reg=before.regs reg
  segments : called.segments=before.segments
  flags : called.flags=before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord called .ss offset=loadWord before .ss offset

theorem get_list_object_entry_resources {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (code : RuntimeCodeLoaded before)
    (entry : before.ip=295) (high : 32768≤scratch)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2)
    (tableSeparate : finish<(before.regs .sp).toNat-2) (world : BiosWorld) :
    GetListObjectEntryPost semantic before (getListObjectCall before) scratch token records finish world := by
  have actual := get_list_object_prelude_execution rep.heap code entry cs ss lower upper world
  have memory := get_list_object_call_eval_memory rep code entry cs ss lower upper fields
  have retainedToken := get_list_object_call_token tokenRep high entry rep.heap.ds ss lower upper
  have symbols := get_list_object_call_symbols scan entry rep.heap.ds ss lower upper tableSeparate
  have regs := get_list_object_call_registers before
  have stackNat : ((getListObjectCall before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [regs.1]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  exact ⟨actual.1,actual.2.1,memory,retainedToken,symbols,actual.2.2.2.1,actual.2.2.2.2.1,
    regs.1,stackNat,get_list_object_call_return_word entry,regs.2.1,regs.2.2.1,regs.2.2.2,
    fun offset above bounded => get_list_object_call_caller_word entry ss lower upper above bounded⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_object_call_token
#print axioms SectorLisp.X86.get_list_object_call_caller_word
#print axioms SectorLisp.X86.get_list_object_entry_resources
