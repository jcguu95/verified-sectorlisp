import SectorLisp.X86.ApplyCarObservedFirstReturn
import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.BiosExecutionFirstStop

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Apply's existence target uses the same common initial entry/invariant as
its universal actual-return target. A real operational first return and full
post/representation/exact world/events must be produced by the machine proof. -/
def RuntimeApplyFirstReturnGoal (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (function arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeApplyEntry input before limit reserve function arguments environment →
    RuntimeRecursiveInvariant input →
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world output.eval.world events ∧
      ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world output.eval.world events

/-- Decoded header6 and CAR tail8 construct a finite execution independently
of observed-return success. TEST false is selected only for the existence
witness. Its first-stop extraction is then proved to have fourteen steps and
the same complete semantic/caller/heap/name/cache/spare/world contract. -/
theorem runtime_apply_car_first_return {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments first rest value other environment : Ptr} {before : State}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom 34) arguments environment)
    (invariant : RuntimeRecursiveInvariant semantic)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        14 before actual semantic.eval.world semantic.eval.world [] ∧
      ApplyProcedurePost semantic.eval semantic.eval before actual value ∧ RuntimeSpareRep semantic actual limit ∧
      ArchitectureCore.Steps 14 before actual ∧
      BiosExecution 14 before actual semantic.eval.world semantic.eval.world [] := by
  have headerTrace := apply_builtin_header_runtime parent.functionWord (by decide) parent.code parent.entry false
  have dispatchFrame := apply_dispatch_frame false before
  have headerFrame := builtin_header_frame (applyDispatch false before)
  have dispatchIp := apply_atom_dispatch_ip parent.functionWord (by decide) parent.entry false
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans parent.functionWord
  have tailWord : (builtinHeader4 (applyDispatch false before)).regs .ax=34 :=
    (headerFrame.registers .ax (by decide)).trans dispatchWord
  have tailIp : (builtinHeader4 (applyDispatch false before)).ip=260 := by
    simpa using (builtin_header_ips (symbol := 34) dispatchWord (by decide) dispatchIp).2.2.2
  have tailCode : RuntimeCodeLoaded (builtinHeader4 (applyDispatch false before)) := by
    intro index inside
    simpa only [headerFrame.memory,headerFrame.segments,dispatchFrame.memory,dispatchFrame.segments]
      using parent.code index inside
  have tail := car_builtin_tail_runtime tailWord tailCode tailIp
  have raw := bios_execution_append (bios_execution_base_steps headerTrace semantic.eval.world)
    (bios_execution_base_steps tail semantic.eval.world)
  have fullBios : BiosExecution 14 before (applyCarRun false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append,applyCarRun] using raw
  have fullPost := (apply_car_execution parent.representation.runtime.evaluation cell firstCell
    parent.functionWord parent.argumentsWord parent.code parent.entry parent.room.upper false).2
  have crossed : (before.regs .sp).toNat<((applyCarRun false before).regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat <
      ((before.regs .sp).toNat + 2) % 65536
    have upper := parent.room.upper
    have noWrap : (before.regs .sp).toNat + 2 < 65536 := by omega
    rw [Nat.mod_eq_of_lt noWrap]
    omega
  obtain ⟨count,actual,after,events,countBound,firstTrace,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current => (before.regs .sp).toNat < (current.regs .sp).toNat)
      fullBios crossed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_car_observed_first_return parent.functionWord parent.code parent.entry parent.room.upper firstTrace
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_apply_car_observed_goal cell firstCell before parent invariant count actual after events firstTrace
  rw [countSame,worldSound,eventSound] at firstTrace actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,firstTrace,post,rep,actualCpu,actualBios⟩

/-- Canonical CAR supplies the common Apply first-return existence target. -/
theorem runtime_apply_car_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments first rest value other environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom 34) arguments environment value [] := by
  intro before parent invariant
  obtain ⟨actual,first,post,rep,cpu,bios⟩ := runtime_apply_car_first_return parent invariant cell firstCell
  exact ⟨14,actual,first,post,rep,cpu,bios⟩

/-- The existing CAR kind derives34 before constructing the first return. -/
theorem runtime_apply_car_kind_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr} (kind : AssemblyLisp.builtinKind symbol=.car)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment value [] := by
  have same := (pure_builtin_singleton_tags symbol).2 kind
  subst symbol
  exact runtime_apply_car_first_return_goal cell firstCell

/-- Complete CAR base case: constructive actual return existence and full
correctness of every admitted actual first return under the common resources. -/
theorem runtime_apply_car_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr} (kind : AssemblyLisp.builtinKind symbol=.car)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment value [] ∧
      RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment value [] := by
  exact ⟨runtime_apply_car_kind_first_return_goal kind cell firstCell,
    runtime_apply_car_kind_observed_goal kind cell firstCell⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.RuntimeApplyFirstReturnGoal
#print axioms SectorLisp.X86.runtime_apply_car_first_return
#print axioms SectorLisp.X86.runtime_apply_car_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_car_kind_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_car_first_return_refines
