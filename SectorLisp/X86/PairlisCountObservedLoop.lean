import SectorLisp.X86.PairlisObservedIteration
import SectorLisp.X86.PairlisRefinement

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_pairlis_runtime_same {semantic : RuntimeEvalState} {data : Lisp.State}
    (same : semantic.eval.data=data) : runtimePairlis semantic data=semantic := by
  unfold runtimePairlis
  rw [←same]
  cases semantic with
  | mk evaluation records finish => cases evaluation; rfl

private theorem observed_pairlis_runtime_binding (semantic : RuntimeEvalState)
    (p q environment : Ptr) (data : Lisp.State) :
    runtimePairlis
      (runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment) data =
      runtimePairlis semantic data := rfl

/-- Induction on the original finite PairlisCount derives the actual loop
prefix from an arbitrary first-stop observation. Every binding consumes the
actual25-step iteration, including its recovered TEST AF; NIL consumes the
actual2-step dispatch to404. The same observed endpoint, BIOS worlds and events
remain in the suffix. No successful machine run, chosen count, terminal state
or output representation is an input premise. Original reserve, names, cache,
atomic map and inclusive spare bytes survive at the derived continuation. -/
theorem runtime_pairlis_count_bounded_until {halt : State → Prop}
    {data finalData : Lisp.State} {parameters arguments environment result : Ptr}
    {rounds limit reserve ceiling : Nat} {actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : RuntimeEvalState) (same : semantic.eval.data=data) {before : State}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=344)
    (covered : 4≤reserve)
    (parameterWord : before.regs .di=encodePtr parameters)
    (argumentWord : before.regs .si=encodePtr arguments)
    (space : data.next+2*rounds<8192)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    {count : Nat} (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ (out : State) (remaining : Nat),
      count=AssemblyLisp.pairlisInstructionCount rounds+remaining ∧
      BiosExecutionUntil halt remaining out actual world after events ∧
      PairlisRunPost semantic.eval before out finalData result ∧
      RuntimeSpareRep (runtimePairlis semantic finalData) out limit ∧
      RuntimeCallPre (runtimePairlis semantic finalData) out limit reserve result := by
  revert semantic same before parent entry parameterWord argumentWord space bounded count observed
  induction run with
  | nil data arguments environment =>
    intro semantic same before parent entry parameterWord argumentWord space bounded count observed
    obtain ⟨auxiliary,remaining,cost,suffix,common,continuation⟩ :=
      runtime_pairlis_empty_bounded_until parent entry parameterWord bounded excluded observed
    have empty : before.regs .di=0 := by simpa [encodePtr] using parameterWord
    have post := pairlis_nil_run_post same parent.representation.runtime.evaluation
      parent.code entry empty parent.environmentWord parent.environmentBound auxiliary
    have finalCommon : RuntimeCallPre (runtimePairlis semantic data)
        (pairlisDispatch auxiliary before) limit reserve environment := by
      rw [observed_pairlis_runtime_same same]
      exact common
    refine ⟨pairlisDispatch auxiliary before,remaining,?_,suffix,post,
      finalCommon.representation,finalCommon⟩
    simpa only [AssemblyLisp.pairlisInstructionCount,Nat.mul_zero,Nat.zero_add] using cost
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same before parent entry parameterWord argumentWord space bounded count observed
    have inputParameters : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentSpace : semantic.eval.data.next+2<8192 := by rw [same]; omega
    obtain ⟨auxiliary,suffixCount,prefixCost,suffix,iteration,nextParent⟩ :=
      runtime_pairlis_iteration_bounded_until parent entry covered inputParameters inputArguments
        parameterWord argumentWord currentSpace bounded excluded observed
    let nextSemantic :=
      runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment
    have nextSame : nextSemantic.eval.data=
        Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.eval.data p q) (.cell semantic.eval.data.next) environment = _
      rw [same]
    have nextCommon : RuntimeCallPre nextSemantic (pairlisIteration auxiliary before)
        limit reserve (.cell (data.next+1)) := by
      rw [←same]
      exact nextParent
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds<8192 := by
      change data.next+2+2*rounds<8192
      omega
    have nextBounded : ((pairlisIteration auxiliary before).regs .sp).toNat≤ceiling := by
      rw [iteration.stack]
      exact bounded
    obtain ⟨out,remaining,suffixCost,remainder,suffixPost,spare,common⟩ :=
      ih nextSemantic nextSame nextCommon iteration.entry iteration.parameters iteration.arguments
        nextSpace nextBounded suffix
    have nextPost : PairlisRunPost (pairlisBindingState semantic.eval p q environment)
        (pairlisIteration auxiliary before) out finalData result := suffixPost
    have finalSpare : RuntimeSpareRep (runtimePairlis semantic finalData) out limit := by
      simpa only [nextSemantic,observed_pairlis_runtime_binding] using spare
    have finalCommon : RuntimeCallPre (runtimePairlis semantic finalData) out limit reserve result := by
      simpa only [nextSemantic,observed_pairlis_runtime_binding] using common
    refine ⟨out,remaining,?_,remainder,pairlis_run_post_transport iteration nextPost,
      finalSpare,finalCommon⟩
    rw [AssemblyLisp.pairlis_instruction_count_succ]
    omega

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_pairlis_count_bounded_until
