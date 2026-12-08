import SectorLisp.X86.EvalCellObservedEntry
import SectorLisp.X86.EvalQuoteRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private def quoteCarOffset (returned : Bool) : Nat := if returned then 387 else 385
private def quoteCarLength (returned : Bool) : Nat := if returned then 1 else 2
private def quoteCarInstruction (returned : Bool) : RuntimeCore.Instruction :=
  if returned then .base (.base (.core .ret))
  else .base (.base (.core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))))

/-- The actual shared CAR MOV385/RET387 CPU head is decoded from the pinned
binary. Its fixed action retains the same first-stop tail/world/events. -/
theorem quote_car_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (returned : Bool)
    (entry : before.ip=BitVec.ofNat 16 (quoteCarOffset returned)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute false (quoteCarInstruction returned) (quoteCarLength returned) before)
        out world after events := by
  have certificate : ∀ suffix : List Nat,
      RuntimeCore.decode ((List.range (quoteCarLength returned)).map
        (fun i => binaryByte (quoteCarOffset returned+i)) ++ suffix)=
        some (quoteCarInstruction returned,quoteCarLength returned) := by
    intro suffix
    cases returned <;> cases suffix <;> rfl
  have consumed := fetch_runtime_prefix code (quoteCarOffset returned) (quoteCarLength returned) entry
    (by cases returned <;> decide) (by cases returned <;> decide)
  have decoded := certificate ((fetch before).drop (quoteCarLength returned))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,transition⟩ := first
  have taken := RuntimeCore.runtime_step_window (instruction := quoteCarInstruction returned)
    (length := quoteCarLength returned) code (quoteCarOffset returned) (quoteCarLength returned) entry
    (by cases returned <;> decide) (by cases returned <;> decide) certificate auxiliary
  have fixed : RuntimeCore.execute auxiliary (quoteCarInstruction returned) (quoteCarLength returned) before=
      RuntimeCore.execute false (quoteCarInstruction returned) (quoteCarLength returned) before := by
    cases returned <;> rfl
  have same := (Option.some.inj (transition.symm.trans taken)).trans fixed
  rw [same] at tail
  exact ⟨remaining,cost,tail⟩

/-- A shared CAR first return has unrestricted observed count. MOV keeps SP,
then nonwrapping RET crosses the original ceiling and forces a zero tail.
The two-step count, actual endpoint, empty events and same world follow. -/
theorem quote_car_observed_first_return {count : Nat} {before actual : State}
    {world next : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=385)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world next events) :
    count=2 ∧ actual=car2 before ∧ next=world ∧ events=[] := by
  obtain ⟨moveCount,moveCost,moveTail⟩ := quote_car_until_cpu_head code false entry (by simp) observed
  change BiosExecutionUntil _ moveCount (car1 before) actual world next events at moveTail
  have moveCode : RuntimeCodeLoaded (car1 before) := code
  have moveSp : (car1 before).regs .sp=before.regs .sp := rfl
  have moveIp : (car1 before).ip=387 := by
    change before.ip+2=387
    rw [entry]
    rfl
  obtain ⟨remaining,retCost,tail⟩ := quote_car_until_cpu_head moveCode true moveIp
    (by simpa only [moveSp] using Nat.lt_irrefl (before.regs .sp).toNat) moveTail
  change BiosExecutionUntil _ remaining (car2 before) actual world next events at tail
  have crossed : (before.regs .sp).toNat<((car2 before).regs .sp).toNat := by
    rw [(car_result before).2.2.1]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    omega
  have stopped := bios_until_at_stop tail crossed
  exact ⟨by have remainingZero := stopped.1; omega,stopped.2.1.symm,stopped.2.2.1.symm,stopped.2.2.2⟩

/-- An arbitrary observed QUOTE first return must traverse the actual ten
instructions. Original heap fetch derives high cell dispatch and CMP12 ZF;
the same retained remainder is carried through JE422 to CAR385/RET387.
No selected AF, matching count or successful recursive endpoint is assumed. -/
theorem eval_quote_observed_first_return {semantic : AssemblyLisp.EvalState}
    {count address : Nat} {before actual : State} {arguments value rest : Ptr}
    {world next : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic arguments=some (value,rest))
    (word : before.regs .ax=encodePtr (.cell address)) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world next events) :
    ∃ auxiliary, count=10 ∧ actual=evalQuoteRun auxiliary before ∧ next=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bound
    omega
  obtain ⟨auxiliary,dispatchCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,dispatchIp⟩ :=
    eval_cell_bounded_until_dispatch code entry (eval_cell_word_high rep.heap cell word)
      (Nat.le_refl _) excluded observed
  have dispatchSp := congrFun dispatchFrame.registers .sp
  obtain ⟨headerCount,headerCost,headerTail,headerCode,headerFrame,headerIp⟩ :=
    eval_cell_bounded_until_header dispatchCode dispatchIp
      (by simpa only [dispatchSp] using Nat.le_refl (before.regs .sp).toNat) excluded dispatchTail
  have sourceRep := eval_readonly_memory rep dispatchFrame
  have sourceWord := (congrFun dispatchFrame.registers .ax).trans word
  have words := assembly_fetch_words sourceRep cell
  have operatorWord : loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)=BitVec.ofNat 16 12 := by
    rw [sourceWord]
    exact words.2.1
  have zero := eval_cell_quote_zero operatorWord
  have headerSp : (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide) (by decide) (by decide)).trans dispatchSp
  obtain ⟨carCount,branchCost,branchTail⟩ := eval_cell_until_cpu_head headerCode .quoteBranch headerIp
    (excluded _ (by simpa only [headerSp] using Nat.le_refl (before.regs .sp).toNat)) headerTail
  change BiosExecutionUntil _ carCount (evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary before)))
    actual world next events at branchTail
  have branchFrame := eval_quote_branch_frame (evalCell4 (evalCellDispatch auxiliary before))
  have carCode : RuntimeCodeLoaded (evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary before))) := by
    intro index inside
    simpa only [branchFrame.memory,branchFrame.segments] using headerCode index inside
  have carSp : (evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary before))).regs .sp=before.regs .sp :=
    (congrFun branchFrame.registers .sp).trans headerSp
  have firstCar : BiosExecutionUntil
      (fun current => ((evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary before))).regs .sp).toNat<
        (current.regs .sp).toNat) carCount (evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary before)))
      actual world next events := by
    simpa only [carSp] using branchTail
  have result := quote_car_observed_first_return carCode (eval_quote_branch_ip headerIp zero)
    (by simpa only [carSp] using upper) firstCar
  have stateSame : actual=evalQuoteRun auxiliary before := result.2.1
  exact ⟨auxiliary,by have carCountSame := result.1; omega,stateSame,result.2.2.1,result.2.2.2,
    bios_until_steps observed,bios_until_raw observed⟩

/-- QUOTE discharges the uniform Eval observed goal: complete actual caller
return/old heap/names/cache/spare RAM, exact empty events and unchanged world.
Both typed fetches are semantic premises; no machine output oracle is used. -/
theorem runtime_eval_quote_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve address : Nat}
    {arguments value rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    RuntimeEvalObservedGoal semantic semantic limit reserve (.cell address) environment value [] := by
  intro before parent invariant count actual next actualEvents observed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    eval_quote_observed_first_return parent.representation.runtime.evaluation cell argumentCell
      parent.expressionWord parent.direction parent.code parent.entry parent.room.upper observed
  have refinement := eval_quote_execution parent.representation.runtime.evaluation cell argumentCell
    parent.expressionWord parent.direction parent.code parent.entry auxiliary
  have post := eval_readonly_procedure_post parent.code refinement.2.1 refinement.2.2.1
  have rep := runtime_spare_readonly_rep parent.representation refinement.2.2.1
    refinement.2.1.memory refinement.2.1.segments
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.quote_car_until_cpu_head
#print axioms SectorLisp.X86.quote_car_observed_first_return
#print axioms SectorLisp.X86.eval_quote_observed_first_return
#print axioms SectorLisp.X86.runtime_eval_quote_observed_goal
