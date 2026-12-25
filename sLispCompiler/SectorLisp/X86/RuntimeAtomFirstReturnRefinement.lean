import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.ApplyAtomObservedFirstReturn
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem atom_runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Independent finite decoded ATOM execution retains all three arbitrary
logical auxiliary choices. Actual DI sign selects the tail; no semantic
boolean, observed termination or firmware effect supplies the runtime trace. -/
theorem observed_apply_atom_runtime {before : State} (word : before.regs .ax=50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (dispatchAuxiliary testAuxiliary xorAuxiliary : Bool) :
    RuntimeCore.Steps 10 before (applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before) := by
  have header := apply_builtin_header_runtime (symbol := 50) word (by decide) code entry dispatchAuxiliary
  have dispatchFrame := apply_dispatch_frame dispatchAuxiliary before
  have headerFrame := builtin_header_frame (applyDispatch dispatchAuxiliary before)
  have dispatchIp := apply_atom_dispatch_ip (symbol := 50) word (by decide) entry dispatchAuxiliary
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have tailIp : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).ip=367 := by
    simpa using (builtin_header_ips (symbol := 50) dispatchWord (by decide) dispatchIp).2.2.2
  have tailCode : RuntimeCodeLoaded (builtinHeader4 (applyDispatch dispatchAuxiliary before)) := by
    intro index inside
    simpa only [headerFrame.memory,headerFrame.segments,dispatchFrame.memory,dispatchFrame.segments]
      using code index inside
  exact atom_runtime_append header (atom_tail_runtime tailCode tailIp testAuxiliary xorAuxiliary)

/-- A finite real ten-step execution constructs ATOM's first return under
the common initial entry/invariant. Choosing false auxiliary flags supplies
only an existence witness; correctness still covers every observed AF choice. -/
theorem runtime_apply_atom_first_return {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments first rest environment : Ptr} {before : State}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom 50) arguments environment)
    (invariant : RuntimeRecursiveInvariant semantic)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        10 before actual semantic.eval.world semantic.eval.world [] ∧
      ApplyProcedurePost semantic.eval semantic.eval before actual (AssemblyLisp.atomResult first) ∧
      RuntimeSpareRep semantic actual limit ∧ ArchitectureCore.Steps 10 before actual ∧
      BiosExecution 10 before actual semantic.eval.world semantic.eval.world [] := by
  have finite := observed_apply_atom_runtime parent.functionWord parent.code parent.entry false false false
  have fullBios := bios_execution_base_steps finite semantic.eval.world
  have fullPost := (apply_atom_execution parent.representation.runtime.evaluation cell
    parent.functionWord parent.argumentsWord parent.code parent.entry parent.room.upper false false false).2
  have crossed : (before.regs .sp).toNat<((applyAtomRun false false false before).regs .sp).toNat := by
    rw [fullPost.stack]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two]
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,events,countBound,firstTrace,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) fullBios crossed
  obtain ⟨dispatchAuxiliary,testAuxiliary,xorAuxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_atom_observed_first_return parent.functionWord parent.code parent.entry parent.room.upper firstTrace
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_apply_atom_observed_goal cell before parent invariant count actual after events firstTrace
  rw [countSame,worldSound,eventSound] at firstTrace actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,firstTrace,post,rep,actualCpu,actualBios⟩

/-- ATOM supplies the same common Apply existence target as other primitive
cases, with the semantic first-argument boolean and exact world/events. -/
theorem runtime_apply_atom_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments first rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom 50) arguments environment (AssemblyLisp.atomResult first) [] := by
  intro before parent invariant
  obtain ⟨actual,firstTrace,post,rep,cpu,bios⟩ := runtime_apply_atom_first_return parent invariant cell
  exact ⟨10,actual,firstTrace,post,rep,cpu,bios⟩

/-- The existing semantic ATOM kind singles out50 before constructing the
actual first-return witness. -/
theorem runtime_apply_atom_kind_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest environment : Ptr} (kind : AssemblyLisp.builtinKind symbol=.atom)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.atomResult first) [] := by
  have same := (pure_builtin_singleton_tags symbol).1 kind
  subst symbol
  exact runtime_apply_atom_first_return_goal cell

/-- Complete ATOM base case pairs constructive first-return existence with
full correctness of every actual first return under identical entry, invariant
and resources, retaining all independent logical flags in the universal half. -/
theorem runtime_apply_atom_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest environment : Ptr} (kind : AssemblyLisp.builtinKind symbol=.atom)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.atomResult first) [] ∧
      RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.atomResult first) [] := by
  exact ⟨runtime_apply_atom_kind_first_return_goal kind cell,runtime_apply_atom_kind_observed_goal kind cell⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.observed_apply_atom_runtime
#print axioms SectorLisp.X86.runtime_apply_atom_first_return
#print axioms SectorLisp.X86.runtime_apply_atom_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_atom_kind_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_atom_first_return_refines
