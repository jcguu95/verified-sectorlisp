import SectorLisp.X86.EvconBranches
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem evcon_bios_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- POP/TEST/JZ is a CPU-only prefix for either admitted TEST AF choice. -/
theorem evcon_return_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 397) (auxiliary : Bool) :
    RuntimeCore.Steps 3 st (evconReturnDispatch auxiliary st) := by
  have firstCode : RuntimeCodeLoaded (evconRestore st) := loaded
  have secondCode : RuntimeCodeLoaded (evconPredicateTest auxiliary st) := firstCode
  have firstIp : (evconRestore st).ip = 398 := by
    simp [evconRestore,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide
  have secondIp : (evconPredicateTest auxiliary st).ip = 400 := by
    simp [evconPredicateTest,evconRestore,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide
  exact .succ ⟨false,evcon_return_site_step loaded .restore entry false⟩
    (.succ ⟨auxiliary,evcon_return_site_step firstCode .test firstIp auxiliary⟩
      (.succ ⟨false,evcon_return_site_step secondCode .branch secondIp false⟩ (.zero _)))

/-- The four NIL-return instructions fetch the current tail without BIOS. -/
theorem evcon_skip_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 397) (nil : st.regs .ax = 0) (auxiliary : Bool) :
    RuntimeCore.Steps 4 st (evconSkipped auxiliary st) := by
  have frame := evcon_return_frame auxiliary st
  have code : RuntimeCodeLoaded (evconReturnDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have target : (evconReturnDispatch auxiliary st).ip = 388 := by
    change (evconReturnDispatch auxiliary st).ip = BitVec.ofNat 16 388
    simpa only [if_pos nil] using evcon_return_ip entry auxiliary
  have action : RuntimeCore.Steps 1 (evconReturnDispatch auxiliary st) (evconSkipped auxiliary st) :=
    .succ ⟨false,evcon_return_site_step code .skip target false⟩ (.zero _)
  exact evcon_bios_runtime_append (evcon_return_runtime_steps loaded entry auxiliary) action

/-- The selected PUSH and actual three-instruction EvCadr suffix require
only code and real stack separation. Their CPU execution does not assume a
semantic body pointer, heap postcondition, or firmware behavior. -/
theorem evcon_selected_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 402) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    RuntimeCore.Steps 4 st (evconSelectedBody st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have code := push_runtime_loaded loaded layout (.memory ⟨some .di,none,0,.ds⟩) 2
  have target : (evconSelectedPush st).ip = 404 := by
    simp [evconSelectedPush,execute,storeWord,setMemory,setReg,setIp,entry]
  have prefixRun : RuntimeCore.Steps 1 st (evconSelectedPush st) :=
    .succ ⟨false,evcon_return_site_step loaded .selected entry false⟩ (.zero _)
  have suffixRun := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (evcadr_steps code target).1)
  exact evcon_bios_runtime_append prefixRun suffixRun

/-- A nonzero actual AX chooses the seven CPU instructions through body
Eval409, preserving the BIOS world with no events. -/
theorem evcon_selected_runtime_continuation {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 397) (nonzero : st.regs .ax ≠ 0)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (auxiliary : Bool) :
    RuntimeCore.Steps 7 st (evconSelectedBody (evconReturnDispatch auxiliary st)) := by
  have frame := evcon_return_frame auxiliary st
  have code : RuntimeCodeLoaded (evconReturnDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have target : (evconReturnDispatch auxiliary st).ip = 402 := by
    change (evconReturnDispatch auxiliary st).ip = BitVec.ofNat 16 402
    simpa only [if_neg nonzero] using evcon_return_ip entry auxiliary
  have stackNat : ((evconReturnDispatch auxiliary st).regs .sp).toNat = (st.regs .sp).toNat+2 := by
    rw [frame.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 from by decide]
    have bounded := (st.regs .sp).isLt
    omega
  have selected := evcon_selected_runtime_steps code target
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  exact evcon_bios_runtime_append (evcon_return_runtime_steps loaded entry auxiliary) selected

/-- NIL branch has both its derived semantic tail entry and exact world
conformance; TEST AF is explicit and never used as an I/O assumption. -/
theorem evcon_skip_bios_refines {semantic : AssemblyLisp.EvalState} {st : State}
    {clauses ignored tail : Ptr} (rep : EvalMemoryRep semantic st)
    (current : AssemblyLisp.fetch semantic clauses = some (ignored,tail))
    (saved : loadWord st .ss (st.regs .sp) = encodePtr clauses) (nil : st.regs .ax = 0)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397) (bx : st.regs .bx = 2)
    (auxiliary : Bool) :
    BiosExecution 4 st (evconSkipped auxiliary st) semantic.world semantic.world [] ∧
      EvconSkipPost semantic st (evconSkipped auxiliary st) tail := by
  exact ⟨bios_execution_base_steps (evcon_skip_runtime_steps loaded entry nil auxiliary) semantic.world,
    (evcon_skip_entry rep current saved nil loaded entry bx auxiliary).2.1⟩

/-- The selected semantic body contract is recovered from the actual
CPU trace; its BIOS world is unchanged. Current heap fetches and atomic/stack
bounds discharge the existing architecture post for this concrete endpoint. -/
theorem evcon_selected_bios_refines {semantic : AssemblyLisp.EvalState} {st : State}
    {predicate clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    (rep : EvalMemoryRep semantic st)
    (predicateWord : st.regs .ax = encodePtr predicate) (predicateBound : PtrInHeap semantic.data.next predicate)
    (nonNil : predicate ≠ .atom 0)
    (savedClauses : loadWord st .ss (st.regs .sp) = encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic clauses = some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic currentClause = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic bodyTail = some (body,rest))
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat) (auxiliary : Bool) :
    BiosExecution 7 st (evconSelectedBody (evconReturnDispatch auxiliary st)) semantic.world semantic.world [] ∧
      EvconBodyContinuationPost semantic st (evconSelectedBody (evconReturnDispatch auxiliary st))
        currentClause bodyTail body := by
  have nonzero := evcon_non_nil_word rep.heap.capacity predicateBound predicateWord nonNil
  have bios := bios_execution_base_steps
    (evcon_selected_runtime_continuation loaded entry nonzero cs ss lower upper auxiliary) semantic.world
  obtain ⟨out,steps,post,allActual⟩ := evcon_body_after_predicate rep predicateWord predicateBound nonNil
    savedClauses clausesCell tailCell bodyCell loaded entry bx cs ss lower upper atomicBelow
  exact ⟨bios,allActual _ (bios_execution_steps bios)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_return_runtime_steps
#print axioms SectorLisp.X86.evcon_skip_runtime_steps
#print axioms SectorLisp.X86.evcon_selected_runtime_steps
#print axioms SectorLisp.X86.evcon_selected_runtime_continuation
#print axioms SectorLisp.X86.evcon_skip_bios_refines
#print axioms SectorLisp.X86.evcon_selected_bios_refines
