/- The original finite READ source retains all old records and heap cells.
   These source consequences apply to the SAME actual returned representation,
   independently of future machine-success or RAM-frame assumptions.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReadSourceFirstObjectCertificate
import SectorLisp.AssemblyReadNames
import SectorLisp.AssemblyReadHeap
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144

theorem fullImage_read_source_retained_state
    {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment value : Ptr}
    {observations : List BiosEvent}
    (source : RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read) :
    input.finish≤output.finish ∧ (∃ added,output.records=input.records++added) ∧
    input.eval.data.next≤output.eval.data.next ∧
    OldAgree input.eval.data.heap output.eval.data.heap input.eval.data.next ∧
    output.eval.atomicFields=input.eval.atomicFields := by
  obtain ⟨first,finalState,objectEvents,objectBudget,observed,certificate,outputEq,_,_,_⟩ :=
    fullImage_read_source_first_object_certificate source kind
  have object := AssemblyReader.object_stack_semantics certificate
  have names := AssemblyReader.read_object_name_frame object
  have heap := AssemblyReader.read_object_heap_frame object
  change input.finish≤finalState.finish ∧ (∃ added,finalState.records=input.records++added) at names
  change input.eval.data.next≤finalState.eval.data.next ∧
    OldAgree input.eval.data.heap finalState.eval.data.heap input.eval.data.next ∧
    finalState.eval.atomicFields=input.eval.atomicFields at heap
  rw [outputEq]
  exact ⟨names.1,names.2,heap.1,heap.2.1,heap.2.2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_source_retained_state
