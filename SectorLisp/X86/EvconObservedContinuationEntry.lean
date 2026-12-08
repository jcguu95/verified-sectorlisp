import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.EvconRuntimeSpareBios
import SectorLisp.X86.RuntimeTailCallEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_evcon_base_action (site : EvconReturnSite) (notTest : site≠.test)
    (before : State) (auxiliary : Bool) :
    RuntimeCore.execute auxiliary (evconReturnSiteInstruction site) (evconReturnSiteLength site) before=
      RuntimeCore.execute false (evconReturnSiteInstruction site) (evconReturnSiteLength site) before := by
  cases site <;> first | rfl | exact False.elim (notTest rfl)

/-- Consume one actual pinned return instruction, retaining the actual TEST
AF and the same guarded tail. CPU decode excludes a firmware substitution. -/
theorem evcon_return_until_cpu_head {halt : State → Prop} {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvconReturnSite)
    (entry : before.ip=BitVec.ofNat 16 (evconReturnSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (evconReturnSiteInstruction site) (evconReturnSiteLength site) before)
        actual world after events := by
  have consumed := fetch_runtime_prefix code (evconReturnSiteOffset site) (evconReturnSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := evcon_return_site_certificate site ((fetch before).drop (evconReturnSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,current,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := evcon_return_site_cases code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- POP397/TEST398/JZ400 is recovered from the original first-stop trace.
All intermediate SPs equal the nonwrapping returned SP plus two. The actual
TEST AF is retained; neither NIL nor selected is assumed by this dispatch. -/
theorem evcon_return_dispatch_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=397)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evconReturnDispatch auxiliary before) actual world after events ∧
      RuntimeCodeLoaded (evconReturnDispatch auxiliary before) ∧ EvconReturnFrame before (evconReturnDispatch auxiliary before) := by
  obtain ⟨restoreAuxiliary,count1,cost1,tail1⟩ := evcon_return_until_cpu_head code .restore entry
    (excluded _ (by omega)) observed
  rw [observed_evcon_base_action .restore (by decide) _ restoreAuxiliary] at tail1
  change BiosExecutionUntil halt count1 (evconRestore before) actual world after events at tail1
  have restoreCode : RuntimeCodeLoaded (evconRestore before) := code
  have restoreSp : (evconRestore before).regs .sp=before.regs .sp+2 := rfl
  have restoreNat : ((evconRestore before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [restoreSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  have restoreIp : (evconRestore before).ip=398 := by
    simp [evconRestore,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide
  obtain ⟨auxiliary,count2,cost2,tail2⟩ := evcon_return_until_cpu_head restoreCode .test restoreIp
    (excluded _ (by rw [restoreNat]; exact bounded)) tail1
  change BiosExecutionUntil halt count2 (evconPredicateTest auxiliary before) actual world after events at tail2
  have testCode : RuntimeCodeLoaded (evconPredicateTest auxiliary before) := restoreCode
  have testSp : (evconPredicateTest auxiliary before).regs .sp=(evconRestore before).regs .sp := rfl
  have testIp : (evconPredicateTest auxiliary before).ip=400 := by
    simp [evconRestore,evconPredicateTest,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide
  obtain ⟨branchAuxiliary,remaining,cost3,tail3⟩ := evcon_return_until_cpu_head testCode .branch testIp
    (excluded _ (by rw [testSp,restoreNat]; exact bounded)) tail2
  rw [observed_evcon_base_action .branch (by decide) _ branchAuxiliary] at tail3
  change BiosExecutionUntil halt remaining (evconReturnDispatch auxiliary before) actual world after events at tail3
  have frame := evcon_return_frame auxiliary before
  have outCode : RuntimeCodeLoaded (evconReturnDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨auxiliary,remaining,by omega,tail3,outCode,frame⟩

/-- The actual NIL return path refetches the current tail at MOV388 and
supplies its full representation. The four instruction inputs remain below
the same caller ceiling; no recursive remainder completion is assumed. -/
theorem evcon_skipped_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit : Nat}
    {clauses ignored tail : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (rep : RuntimeSpareRep semantic before limit)
    (current : AssemblyLisp.fetch semantic.eval clauses=some (ignored,tail))
    (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses) (nil : before.regs .ax=0)
    (code : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2)
    (upper : (before.regs .sp).toNat+3<32768) (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (evconSkipped auxiliary before) actual world after events ∧
      EvconSkipPost semantic.eval before (evconSkipped auxiliary before) tail ∧
      RuntimeSpareRep semantic (evconSkipped auxiliary before) limit := by
  obtain ⟨auxiliary,skipCount,dispatchCost,dispatchTail,dispatchCode,frame⟩ :=
    evcon_return_dispatch_bounded_until code entry upper bounded excluded observed
  have skipEntry : (evconReturnDispatch auxiliary before).ip=388 := by
    have encoded : (evconReturnDispatch auxiliary before).ip=BitVec.ofNat 16 388 := by
      simpa only [if_pos nil] using evcon_return_ip entry auxiliary
    exact encoded.trans (by decide)
  have skipNat : ((evconReturnDispatch auxiliary before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [frame.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  obtain ⟨skipAuxiliary,remaining,skipCost,tailTrace⟩ := evcon_return_until_cpu_head dispatchCode .skip skipEntry
    (excluded _ (by rw [skipNat]; exact bounded)) dispatchTail
  rw [observed_evcon_base_action .skip (by decide) _ skipAuxiliary] at tailTrace
  change BiosExecutionUntil halt remaining (evconSkipped auxiliary before) actual world after events at tailTrace
  have setup := evcon_skipped_runtime_spare_bios rep current saved nil code entry bx auxiliary
  exact ⟨auxiliary,remaining,by omega,tailTrace,setup.2.1,setup.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_return_until_cpu_head
#print axioms SectorLisp.X86.evcon_return_dispatch_bounded_until
#print axioms SectorLisp.X86.evcon_skipped_bounded_until
