import SectorLisp.X86.InternEntryCallerPrefix
import SectorLisp.X86.InternMissingCopyCallerPrefix
import SectorLisp.X86.InternCopyCallerReturn
import SectorLisp.X86.InternNewNameProcedure

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Full missing-name Intern189 reverse correspondence for an arbitrary
actual finite first-caller-return execution. Its real saved/prepared/search
and copy/return states derive new symbol append and the complete Lisp heap,
atomic fields, cache, token, ordered table and original caller frame.
Append bounds and the next empty byte are explicit INITIAL resources;
no selected total budget or successful output/recursive machine oracle is given. -/
theorem intern_new_name_caller_return {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (missing : firstInitialName token records=none)
    (nonempty : token≠[])
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded st) (entry : st.ip=189)
    (es : st.segments .es=0x7c0) (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (sourceEnd : scratch+token.length+1<65536) (destinationEnd : finish+token.length+1<32768)
    (codeSeparate : 471≤finish) (copyTokenSeparate : finish+token.length+1≤scratch)
    (copyStackSeparate : finish+token.length+1<(st.regs .sp).toNat-2)
    (fields : ∀ offset car cdr, semantic.atomicFields offset=some (car,cdr) → offset+3<finish)
    (empty : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0)
    (run : BiosExecutionUntil (internCallerBoundary st) count st out world after events) :
    InternNewNameProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] := by
  obtain ⟨auxiliary,entryRemaining,entryCost,entryPrefix,entryTail,preparedPost⟩ := intern_entry_caller_prefix rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper
    (by intro offset car cdr defined; have extent := fields offset car cdr defined; omega)
    tokenSeparate (by omega) run
  let prepared := internPreparation4 auxiliary (internSave st)
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  have preparedForward : prepared.flags.direction=false := preparedPost.direction.trans forward
  obtain ⟨searchCount,copyState,copyRemaining,searchCost,searchPrefix,copyTail,copyEntry⟩ :=
    intern_missing_copy_caller_prefix preparedPost.tokenRep preparedPost.scanRep missing preparedPost.saved
      preparedPost.counter countBound preparedEs preparedForward preparedPost.code preparedZero preparedPost.stack
      (intern_search_frame_refl prepared) preparedPost.entry preparedPost.destination entryTail
  have originalScratch : st.regs .cx=BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .cx).isLt
    simp only [scratchStart,BitVec.toNat_ofNat]
    omega
  have preparedCx : prepared.regs .cx=st.regs .cx := preparedPost.registers .cx (by decide) (by decide) (by decide)
  have preparedScratch : prepared.regs .cx=BitVec.ofNat 16 scratch := preparedCx.trans originalScratch
  have preparedStackNat : (prepared.regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [preparedPost.stack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have preparedSs : prepared.segments .ss=0x7c0 := (congrFun preparedPost.segments .ss).trans ss
  have preparedCs : prepared.segments .cs=0x7c0 := (congrFun preparedPost.segments .cs).trans cs
  have preparedEsBoot : prepared.segments .es=0x7c0 := (congrFun preparedPost.segments .es).trans es
  have preparedMemory : prepared.memory=(internSave st).memory := rfl
  have padPoint : (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))).toNat=
      31744+finish+token.length+1 := by
    rw [rep.heap.ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have preparedEmpty : prepared.memory (physical (prepared.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0 := by
    rw [preparedPost.segments,preparedMemory]
    have savedByte := intern_save_byte_frame ss lower upper
      (p := physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))
      (Or.inl (by rw [padPoint]; omega))
    exact savedByte.trans empty
  have copySp : copyState.regs .sp=prepared.regs .sp :=
    copyEntry.frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  have copySpNat : (copyState.regs .sp).toNat=(st.regs .sp).toNat-2 := by rw [copySp,preparedStackNat]
  have copyStack : copyState.regs .sp=st.regs .sp-2 := copySp.trans preparedPost.stack
  have copyDs : copyState.segments .ds=0x7c0 :=
    (congrFun copyEntry.frame.segments .ds).trans ((congrFun preparedPost.segments .ds).trans rep.heap.ds)
  have copyEs : copyState.segments .es=0x7c0 := (congrFun copyEntry.frame.segments .es).trans preparedEsBoot
  have copySs : copyState.segments .ss=0x7c0 := (congrFun copyEntry.frame.segments .ss).trans preparedSs
  have copyCs : copyState.segments .cs=0x7c0 := (congrFun copyEntry.frame.segments .cs).trans preparedCs
  have copyForward : copyState.flags.direction=false := copyEntry.frame.direction.trans preparedForward
  obtain ⟨copyCount,outCode,copyPost,worldSame,eventSame⟩ := intern_copy_caller_return copyEntry.source copyEntry.destination
    copyEntry.counter copyForward copyDs copyEs copySs copyCs sourceEnd destinationEnd codeSeparate
    (by rw [copySpNat]; omega) (by rw [copySpNat]; omega)
    (intern_search_code preparedPost.code copyEntry.frame) copyEntry.entry copyStack copyTail
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_missing_copy_return_execution
    preparedPost.representation preparedPost.tokenRep preparedPost.scanRep missing nonempty preparedScratch copyEntry
    preparedPost.code preparedCs preparedSs preparedEsBoot preparedForward sourceEnd destinationEnd codeSeparate
    copyTokenSeparate (by rw [preparedStackNat]; omega) (by rw [preparedStackNat]; omega) fields preparedEmpty world
  obtain ⟨actualBios,result⟩ := all out (by simpa only [copyCount] using bios_until_steps copyTail)
  have caller : loadWord prepared .ss (st.regs .sp)=loadWord st .ss (st.regs .sp) :=
    preparedPost.callerWords (st.regs .sp) (Nat.le_refl _) upper
  have returned : out.ip=loadWord st .ss (st.regs .sp) := by
    rw [result.returned,preparedPost.stack,intern_saved_stack_pop]
    exact caller
  have outStack : out.regs .sp=st.regs .sp+2 := bios_until_stopped run
  have post : InternNewNameProcedurePost semantic st out scratch finish token records := by
    refine ⟨result.representation,result.code,result.result,result.resultBound,result.restored.trans preparedCx,
      returned,outStack,result.tokenRep,result.scanRep,result.firstMatch,?_,result.segments.trans preparedPost.segments,
      result.direction.trans preparedPost.direction,result.interrupt.trans preparedPost.interrupt,
      result.trap.trans preparedPost.trap,?_⟩
    · intro reg notAx notCx notSp notSi notDi notBp
      exact (result.registers reg notAx notCx notSp notSi notDi).trans (preparedPost.registers reg notSp notBp notDi)
    · intro offset above bounded
      have currentAbove : (prepared.regs .sp).toNat≤offset.toNat := by rw [preparedStackNat]; omega
      exact (result.callerWords offset currentAbove bounded).trans (preparedPost.callerWords offset above bounded)
  exact ⟨post,worldSame,eventSame⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_new_name_caller_return
