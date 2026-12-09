import SectorLisp.X86.BinaryBuiltinObserved
import SectorLisp.X86.ConsObservedFirstReturn
import SectorLisp.X86.RuntimeUniformConsBios
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_cons_kind_identity {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.cons) : symbol=42 := by
  obtain ⟨lower,upper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  by_cases same : symbol=42
  · exact same
  · have eqKind : AssemblyLisp.builtinKind symbol=.eq :=
      (AssemblyLisp.builtin_dispatch_cases symbol).2.mpr ⟨by omega,upper⟩
    rw [eqKind] at kind
    cases kind

/-- Every actual CONS Apply first return has23 decoded instructions. Both
current argument loads determine the real Cons operands; their represented
heap and original caller resources derive store/code separation. The initial
TEST AF is retained, and the same guarded tail passes through both real stores
before nonwrapping RET derives the count, endpoint and exact world/events. -/
theorem apply_cons_observed_first_return {semantic : AssemblyLisp.EvalState}
    {count symbol : Nat} {before actual : State} {arguments p tail q rest : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before)
    (first : AssemblyLisp.fetch semantic arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic tail=some (q,rest))
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (word : before.regs .ax=encodePtr (.atom symbol)) (argumentsWord : before.regs .si=encodePtr arguments)
    (capacity : semantic.data.next+1<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ auxiliary, count=23 ∧
      actual=cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch auxiliary before))) ∧
      after=world ∧ events=[] ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨rangeLower,rangeUpper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have sameTag := observed_cons_kind_identity kind
  have notAtom : symbol≠50 := by omega
  obtain ⟨auxiliary,headerCount,headerCost,headerTail,headerCode,dispatchFrame,headerFrame,headerIp⟩ :=
    apply_builtin_bounded_until_header word (by omega) code entry (Nat.le_refl _) excluded observed
  have dispatch := apply_dispatch_tail_frame rep code auxiliary
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have dispatchArguments := (congrFun dispatchFrame.registers .si).trans argumentsWord
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry auxiliary
  obtain ⟨headerTrace,headerRep,headerCodeAgain,headerIpAgain,pWord,pBound,headerFrameAgain,headerExact⟩ :=
    builtin_header_execution dispatch.representation first dispatchWord (by omega) dispatchArguments dispatch.code dispatchIp
  have headerWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans dispatchWord
  have headerArguments : (builtinHeader4 (applyDispatch auxiliary before)).regs .si=encodePtr arguments :=
    (headerFrame.registers .si (by decide)).trans dispatchArguments
  have headerBx : (builtinHeader4 (applyDispatch auxiliary before)).regs .bx=2 :=
    (headerFrame.registers .bx (by decide)).trans ((congrFun dispatchFrame.registers .bx).trans bx)
  have headerSp : (builtinHeader4 (applyDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide)).trans (congrFun dispatchFrame.registers .sp)
  have headerEntry : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    have encoded : (builtinHeader4 (applyDispatch auxiliary before)).ip=260#16 := by
      simpa only [if_neg notAtom] using headerIp
    exact encoded.trans (by decide)
  obtain ⟨consCount,binaryCost,consTail,consCode,binarySp,binaryIp⟩ :=
    binary_builtin_entry_bounded_until headerWord rangeLower rangeUpper headerCode headerEntry
      (by simpa only [headerSp] using Nat.le_refl (before.regs .sp).toNat) excluded headerTail
  let consEntry := binaryBuiltinEntryRun (builtinHeader4 (applyDispatch auxiliary before))
  have actualOperands := binary_builtin_entry_execution headerRep first second headerWord rangeLower rangeUpper
    headerArguments pWord headerBx headerCode headerEntry
  have consIp : consEntry.ip=240 := by
    rw [sameTag] at binaryIp
    simpa using binaryIp
  have consSp : consEntry.regs .sp=before.regs .sp := binarySp.trans headerSp
  have consBx : consEntry.regs .bx=2 := actualOperands.2.frame.bx.trans headerBx
  have headerCs := (congrFun headerFrame.segments .cs).trans ((congrFun dispatchFrame.segments .cs).trans cs)
  have headerSs := (congrFun headerFrame.segments .ss).trans ((congrFun dispatchFrame.segments .ss).trans ss)
  have consCs : consEntry.segments .cs=0x7c0 := (congrFun actualOperands.2.frame.segments .cs).trans headerCs
  have consSs : consEntry.segments .ss=0x7c0 := (congrFun actualOperands.2.frame.segments .ss).trans headerSs
  have consLower : 512≤(consEntry.regs .sp).toNat := by simpa only [consSp] using lower
  have consUpper : (consEntry.regs .sp).toNat+1<32768 := by simpa only [consSp] using upper
  have layout := machineHeap_cons_layout actualOperands.2.representation.heap capacity consCs consSs consBx consLower consUpper
  have firstCons : BiosExecutionUntil
      (fun current => (consEntry.regs .sp).toNat<(current.regs .sp).toNat)
      consCount consEntry actual world after events := by
    simpa only [consSp] using consTail
  obtain ⟨consCost,same,worldSame,eventsEmpty,consCpu,consBios⟩ :=
    cons_observed_first_return consCode consIp (cons_space_of_layout layout) consUpper firstCons
  exact ⟨auxiliary,by omega,same,worldSame,eventsEmpty,bios_until_steps observed,bios_until_raw observed⟩

/-- Full observed CONS target includes actual heap allocation, complete names,
cache and spare bytes, original caller frame and exact world/events. One-cell
capacity is explicit. Reader/printer contexts instantiate the existing pure
CONS theorem; they supply no firmware, output or child machine hypotheses. -/
theorem runtime_apply_cons_observed_goal (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest))
    (capacity : semantic.eval.data.next+1<8192) :
    RuntimeApplyObservedGoal semantic (AssemblyConcrete.runtimeAlloc semantic p q) limit reserve (.atom symbol) arguments environment
      (.cell semantic.eval.data.next) [] := by
  intro before parent invariant count actual after events observed
  have lower : 512≤(before.regs .sp).toNat := by have bound := parent.room.lower; omega
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_cons_observed_first_return parent.representation.runtime.evaluation first second kind
      parent.functionWord parent.argumentsWord capacity parent.bx parent.cs parent.ss lower parent.room.upper
      parent.code parent.entry observed
  have run := apply_runtime_cons_spare_bios readerContext printContext parent.representation first second kind
    parent.functionWord parent.argumentsWord capacity parent.bx parent.cs parent.ss lower parent.room.upper
    parent.code parent.entry auxiliary
  have post := run.2.1
  have rep := run.2.2
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_cons_observed_first_return
#print axioms SectorLisp.X86.runtime_apply_cons_observed_goal
