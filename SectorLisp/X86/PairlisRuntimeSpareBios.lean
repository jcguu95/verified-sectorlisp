import SectorLisp.X86.PairlisCountLowerFrame
import SectorLisp.X86.PairlisBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The original finite Pairlis semantics supplies a real CPU-only BIOS run
and the full runtime/spare representation. Every actual architectural run of
that same count retains the same represented final data and lower interval.
The common limit and its zero suffix are carried through both allocations in
each round, with no post-Pairlis representation assumed. -/
theorem pairlis_count_runtime_spare_bios {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds limit : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : RuntimeEvalState) (same : semantic.eval.data=data) {machine : State}
    (rep : RuntimeSpareRep semantic machine limit)
    (parameterWord : machine.regs .di=encodePtr parameters) (argumentWord : machine.regs .si=encodePtr arguments)
    (environmentWord : machine.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.eval.data.next environment)
    (forward : machine.flags.direction=false) (loaded : RuntimeCodeLoaded machine) (entry : machine.ip=344)
    (space : data.next+2*rounds<8192) (bx : machine.regs .bx=2)
    (cs : machine.segments .cs=0x7c0) (ss : machine.segments .ss=0x7c0)
    (lower : 516≤(machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(machine.regs .sp).toNat-4)
    (floor : limit<(machine.regs .sp).toNat-4) :
    ∃ out, BiosExecution (AssemblyLisp.pairlisInstructionCount rounds) machine out
        semantic.eval.world semantic.eval.world [] ∧
      PairlisRunPost semantic.eval machine out finalData result ∧
      RuntimeSpareRep (runtimePairlis semantic finalData) out limit ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine actual →
        RuntimeSpareRep (runtimePairlis semantic finalData) actual limit) := by
  obtain ⟨out,bios,post⟩ := pairlis_count_bios_refines run semantic.eval same rep.runtime.evaluation
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  have bounded := rep.spare.bounded
  have frame := pairlis_count_lower_frame run semantic.eval same rep.runtime.evaluation
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow bounded floor (bios_execution_steps bios)
  have represented := runtime_lower_frame_rep (output := runtimePairlis semantic finalData)
    rep post.representation rfl rfl frame
  obtain ⟨other,trace,otherPost,allActual⟩ := pairlis_count_machine_refines run semantic.eval same rep.runtime.evaluation
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  refine ⟨out,bios,post,represented,?_⟩
  intro actual observed
  have actualPost := allActual actual observed
  have actualFrame := pairlis_count_lower_frame run semantic.eval same rep.runtime.evaluation
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow bounded floor observed
  exact runtime_lower_frame_rep (output := runtimePairlis semantic finalData)
    rep actualPost.representation rfl rfl actualFrame

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_runtime_spare_bios
