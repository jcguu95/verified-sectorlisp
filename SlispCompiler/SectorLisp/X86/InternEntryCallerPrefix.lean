import SectorLisp.X86.InternPreparationCallerPrefix
import SectorLisp.X86.InternSaveFrames
import SectorLisp.X86.InternPreparationRep

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Actual PUSH189 is cut from the original arbitrary first-return run.
The saved pointer, code, heap/atomic/token/table representation and callers
are derived from the initial state and real stack store. -/
theorem intern_save_caller_prefix {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish)
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (run : BiosExecutionUntil (internCallerBoundary st) count st out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionPrefix (internCallerBoundary st) 1 st (internSave st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary st) remaining (internSave st) out world after events ∧
      InternSavePost semantic st (internSave st) scratch token records finish := by
  have active : ¬internCallerBoundary st st := intern_caller_same_stack_active rfl
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .save entry
    (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary st) remaining (internSave st) out world after events at tail
  have actual : RuntimeCore.Step st (internSave st) := ⟨auxiliary,intern_site_step code .save entry auxiliary⟩
  have saved := intern_save_represented_execution rep tokenRep scanRep scratchStart scratchFinish code entry cs ss lower upper
    atomicBelow tokenSeparate tableSeparate world
  exact ⟨remaining,equal,bios_prefix_cpu_one active actual world,tail,saved.2.2.1⟩

structure InternEntryCallerPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch finish : Nat) (token : List Byte) (records : List (Nat × List Byte)) : Prop where
  representation : EvalMemoryRep (internPreparedState semantic before) out
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  entry : out.ip=197
  stack : out.regs .sp=before.regs .sp-2
  saved : loadWord out .ss (out.regs .sp)=BitVec.ofNat 16 scratch
  counter : out.regs .bp=BitVec.ofNat 16 (token.length+1)
  destination : out.regs .di=0
  registers : ∀ reg, reg≠.sp → reg≠.bp → reg≠.di → out.regs reg=before.regs reg
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- The five actual instructions from Intern189 establish the full typed
search input while retaining the same arbitrary remaining caller-return
execution. The actual XOR AF is extracted, not selected. Neither a five-step
budget nor a successful preparation machine post is an input premise. -/
theorem intern_entry_caller_prefix {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish)
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (run : BiosExecutionUntil (internCallerBoundary st) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+5 ∧
      BiosExecutionPrefix (internCallerBoundary st) 5 st (internPreparation4 auxiliary (internSave st)) world world [] ∧
      BiosExecutionUntil (internCallerBoundary st) remaining (internPreparation4 auxiliary (internSave st)) out world after events ∧
      InternEntryCallerPost semantic st (internPreparation4 auxiliary (internSave st)) scratch finish token records := by
  obtain ⟨saveRemaining,saveCost,savePrefix,saveTail,savePost⟩ := intern_save_caller_prefix rep tokenRep scanRep
    scratchStart scratchFinish code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate run
  obtain ⟨auxiliary,remaining,prepCost,prepPrefix,tail,prepPost⟩ := intern_preparation_caller_prefix savePost.code savePost.entry
    (intern_caller_saved_stack_active savePost.stack) saveTail
  let prepared := internPreparation4 auxiliary (internSave st)
  have typed := intern_preparation_eval_memory savePost.representation prepPost
  change EvalMemoryRep (internPreparedState semantic st) prepared at typed
  have countNat : (prepared.regs .bp).toNat=token.length+1 :=
    intern_preparation_count prepPost savePost.scratchStart savePost.scratchFinish countBound
  have counter : prepared.regs .bp=BitVec.ofNat 16 (token.length+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [countNat,BitVec.toNat_ofNat]
    omega
  have preparedCode : RuntimeCodeLoaded prepared := by
    unfold RuntimeCodeLoaded
    rw [prepPost.memory,prepPost.segments]
    exact savePost.code
  have savedSp : prepared.regs .sp=(internSave st).regs .sp := prepPost.registers .sp (by decide) (by decide)
  have preparedSaved : loadWord prepared .ss (prepared.regs .sp)=BitVec.ofNat 16 scratch := by
    simp only [loadWord,prepPost.memory,prepPost.segments,savedSp]
    exact savePost.savedPointer
  have post : InternEntryCallerPost semantic st prepared scratch finish token records := by
    refine ⟨typed,intern_preparation_token savePost.tokenRep prepPost,
      intern_preparation_symbol_scan savePost.scanRep prepPost,preparedCode,prepPost.entry,savedSp.trans savePost.stack,
      preparedSaved,counter,prepPost.candidateWord,?_,prepPost.segments.trans savePost.segments,
      prepPost.direction.trans (congrArg (fun flags => flags.direction) savePost.flags),
      prepPost.interrupt.trans (congrArg (fun flags => flags.interrupt) savePost.flags),
      prepPost.trap.trans (congrArg (fun flags => flags.trap) savePost.flags),?_⟩
    · intro reg notSp notBp notDi
      exact (prepPost.registers reg notBp notDi).trans (savePost.registers reg notSp)
    · intro offset above bounded
      have word : loadWord prepared .ss offset=loadWord (internSave st) .ss offset := by
        unfold loadWord
        rw [prepPost.memory,prepPost.segments]
      exact word.trans (savePost.callerWords offset above bounded)
  refine ⟨auxiliary,remaining,by omega,?_,tail,post⟩
  simpa only [List.nil_append] using bios_prefix_append savePrefix prepPrefix

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_save_caller_prefix
#print axioms SectorLisp.X86.intern_entry_caller_prefix
