import SectorLisp.X86.EvconObservedContinuationEntry
import SectorLisp.X86.BiosUntilFullCpuHead

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The shared POP404/CDR405/CAR407 suffix is recovered from an arbitrary
first-stop trace. Its original world/events remain, and the nonwrapping POP
raises SP by two without crossing the supplied outer caller ceiling. -/
theorem evcon_evcadr_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=404)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evCadr3 before) actual world after events := by
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head (evcadr_site_step code .restore entry)
    (excluded _ (by omega)) observed
  change BiosExecutionUntil halt count1 (evCadr1 before) actual world after events at tail1
  have firstCode : RuntimeCodeLoaded (evCadr1 before) := code
  have firstIp : (evCadr1 before).ip=405 := by evcadr_simp; rw [entry]; rfl
  have firstSp : (evCadr1 before).regs .sp=before.regs .sp+2 := rfl
  have firstNat : ((evCadr1 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [firstSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head (evcadr_site_step firstCode .tail firstIp)
    (excluded _ (by rw [firstNat]; exact bounded)) tail1
  change BiosExecutionUntil halt count2 (evCadr2 before) actual world after events at tail2
  have secondCode : RuntimeCodeLoaded (evCadr2 before) := firstCode
  have secondIp : (evCadr2 before).ip=407 := by evcadr_simp; rw [entry]; rfl
  have secondSp : (evCadr2 before).regs .sp=(evCadr1 before).regs .sp := rfl
  obtain ⟨remaining,cost3,tail3⟩ := bios_until_full_cpu_head (evcadr_site_step secondCode .body secondIp)
    (excluded _ (by rw [secondSp,firstNat]; exact bounded)) tail2
  change BiosExecutionUntil halt remaining (evCadr3 before) actual world after events at tail3
  exact ⟨remaining,by omega,tail3⟩

/-- Actual non-NIL return follows seven decoded instructions through body
Eval409. The predicate's bounded encoding selects402. Real PUSH/POP and
current semantic clause/tail/body reads supply the complete body entry and
spare representation, while the original observed AF and guarded tail stay. -/
theorem evcon_selected_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit : Nat}
    {predicate clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : RuntimeSpareRep semantic before limit)
    (predicateWord : before.regs .ax=encodePtr predicate) (predicateBound : PtrInHeap semantic.eval.data.next predicate)
    (nonNil : predicate≠.atom 0) (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic.eval currentClause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (code : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat)
    (floor : limit<(before.regs .sp).toNat) (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=7+remaining ∧
      BiosExecutionUntil halt remaining (evconSelectedBody (evconReturnDispatch auxiliary before)) actual world after events ∧
      EvconBodyContinuationPost semantic.eval before (evconSelectedBody (evconReturnDispatch auxiliary before)) currentClause bodyTail body ∧
      RuntimeSpareRep semantic (evconSelectedBody (evconReturnDispatch auxiliary before)) limit := by
  obtain ⟨auxiliary,pushCount,dispatchCost,dispatchTail,dispatchCode,frame⟩ :=
    evcon_return_dispatch_bounded_until code entry upper bounded excluded observed
  let restored := evconReturnDispatch auxiliary before
  have nonzero := evcon_non_nil_word rep.runtime.evaluation.heap.capacity predicateBound predicateWord nonNil
  have restoredIp : restored.ip=402 := by
    have encoded : restored.ip=BitVec.ofNat 16 402 := by
      simpa only [if_neg nonzero] using evcon_return_ip entry auxiliary
    exact encoded.trans (by decide)
  have restoredNat : (restored.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [frame.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  obtain ⟨pushAuxiliary,cadrCount,pushCost,pushTail⟩ := evcon_return_until_cpu_head dispatchCode .selected restoredIp
    (excluded _ (by rw [restoredNat]; exact bounded)) dispatchTail
  have fixedPush : RuntimeCore.execute pushAuxiliary (evconReturnSiteInstruction .selected)
      (evconReturnSiteLength .selected) restored=evconSelectedPush restored := rfl
  rw [fixedPush] at pushTail
  have restoredCs : restored.segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
  have restoredSs : restored.segments .ss=0x7c0 := (congrFun frame.segments .ss).trans ss
  have layout : StackWordLayout restored (restored.regs .sp-2) :=
    stack_decrement_layout (st := restored) restoredCs restoredSs 2
      (by rw [restoredNat]; omega) (by rw [restoredNat]; omega)
  have pushCode : RuntimeCodeLoaded (evconSelectedPush restored) :=
    push_runtime_loaded dispatchCode layout (.memory ⟨some .di,none,0,.ds⟩) 2
  have pushIp : (evconSelectedPush restored).ip=404 := by
    simp [evconSelectedPush,SectorLisp.X86.execute,storeWord,setMemory,setReg,setIp,restoredIp] <;> decide
  have pushSp : (evconSelectedPush restored).regs .sp=restored.regs .sp-2 := rfl
  have pushNat : ((evconSelectedPush restored).regs .sp).toNat=(before.regs .sp).toNat := by
    rw [pushSp,show (2 : Word)=BitVec.ofNat 16 2 from by decide,
      word_decrement_toNat (restored.regs .sp) 2 (by rw [restoredNat]; omega),restoredNat]
    omega
  obtain ⟨remaining,cadrCost,cadrTail⟩ := evcon_evcadr_bounded_until pushCode pushIp
    (by rw [pushNat]; exact upper) (by rw [pushNat]; exact bounded) excluded pushTail
  change BiosExecutionUntil halt remaining (evconSelectedBody restored) actual world after events at cadrTail
  have setup := evcon_selected_runtime_spare_bios rep predicateWord predicateBound nonNil saved
    clausesCell tailCell bodyCell code entry bx cs ss lower upper atomicBelow floor auxiliary
  exact ⟨auxiliary,remaining,by omega,cadrTail,setup.2.1,setup.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_evcadr_bounded_until
#print axioms SectorLisp.X86.evcon_selected_bounded_until
