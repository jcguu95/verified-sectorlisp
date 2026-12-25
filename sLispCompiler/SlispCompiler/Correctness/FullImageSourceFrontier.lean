import SlispCompiler.Correctness.FullImageCallPre
import SectorLisp.AssemblyConcreteHeapInvariant
import SectorLisp.X86.RuntimeRecursiveInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxHeartbeats 1000000
/- The compiler's static frontier is a source-domain condition. Initial
loader representation and the existing full source heap laws establish and
transport it, including real source collection. Aided by Muse Spark and Codex. -/
def FullImageSourceFrontier (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState) : Prop :=
  image.initialHeap.size≤semantic.eval.data.next

theorem InitialImageRep.source_frontier {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : SectorLisp.X86.State} {world : SectorLisp.X86.BiosWorld}
    (initial : InitialImageRep image semantic machine world) : FullImageSourceFrontier image semantic := by
  unfold FullImageSourceFrontier;rw [initial.frontier];exact Nat.le_refl _

theorem FullImageSourceFrontier.mono {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    (frontier : FullImageSourceFrontier image input) (order : input.eval.data.next≤output.eval.data.next) :
    FullImageSourceFrontier image output := Nat.le_trans frontier order

theorem FullImageCallPre.eval_source_frontier {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {machine : SectorLisp.X86.State} {limit reserve : Nat} {expression localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (pre : FullImageCallPre image input machine limit reserve localEnvironment)
    (frontier : FullImageSourceFrontier image input) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (bounded : SectorLisp.X86.PtrInHeap input.eval.data.next expression)
    (source : AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input expression localEnvironment output result observations) :
    FullImageSourceFrontier image output := by
  have kept := AssemblyConcrete.eval_heap_invariant input.eval.data.next source invariant.valid
    (SectorLisp.X86.ptr_in_heap_old bounded) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  exact frontier.mono kept.2.1.1

theorem FullImageCallPre.evlis_source_frontier {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {machine : SectorLisp.X86.State} {limit reserve : Nat} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (pre : FullImageCallPre image input machine limit reserve localEnvironment)
    (frontier : FullImageSourceFrontier image input) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (bounded : SectorLisp.X86.PtrInHeap input.eval.data.next arguments)
    (source : AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ input arguments localEnvironment output result observations) :
    FullImageSourceFrontier image output := by
  have kept := AssemblyConcrete.evlis_heap_invariant input.eval.data.next source invariant.valid
    (SectorLisp.X86.ptr_in_heap_old bounded) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  exact frontier.mono kept.2.1.1

theorem FullImageCallPre.evcon_source_frontier {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {machine : SectorLisp.X86.State} {limit reserve : Nat} {clauses localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (pre : FullImageCallPre image input machine limit reserve localEnvironment)
    (frontier : FullImageSourceFrontier image input) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (bounded : SectorLisp.X86.PtrInHeap input.eval.data.next clauses)
    (source : AssemblyConcrete.Evcon SectorLisp.X86.readerMachineContext ⟨0,2⟩ input clauses localEnvironment output result observations) :
    FullImageSourceFrontier image output := by
  have kept := AssemblyConcrete.evcon_heap_invariant input.eval.data.next source invariant.valid
    (SectorLisp.X86.ptr_in_heap_old bounded) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  exact frontier.mono kept.2.1.1

theorem FullImageCallPre.apply_source_frontier {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {machine : SectorLisp.X86.State} {limit reserve : Nat} {function arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (pre : FullImageCallPre image input machine limit reserve localEnvironment)
    (frontier : FullImageSourceFrontier image input) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (functionBound : SectorLisp.X86.PtrInHeap input.eval.data.next function)
    (argumentsBound : SectorLisp.X86.PtrInHeap input.eval.data.next arguments)
    (source : AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function arguments localEnvironment output result observations) :
    FullImageSourceFrontier image output := by
  have kept := AssemblyConcrete.apply_heap_invariant input.eval.data.next source invariant.valid
    (SectorLisp.X86.ptr_in_heap_old functionBound) (SectorLisp.X86.ptr_in_heap_old argumentsBound)
    (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  exact frontier.mono kept.2.1.1

theorem FullImageCallPre.pairlis_source_frontier {image : Image} {input : AssemblyConcrete.RuntimeEvalState} {output : Lisp.State}
    {machine : SectorLisp.X86.State} {limit reserve : Nat} {parameters arguments localEnvironment extended : Ptr}
    (pre : FullImageCallPre image input machine limit reserve localEnvironment)
    (frontier : FullImageSourceFrontier image input) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (parametersBound : SectorLisp.X86.PtrInHeap input.eval.data.next parameters)
    (argumentsBound : SectorLisp.X86.PtrInHeap input.eval.data.next arguments)
    (source : AssemblyLisp.Pairlis input.eval.data parameters arguments localEnvironment output extended) :
    FullImageSourceFrontier image (AssemblyConcrete.runtimePairlis input output) := by
  obtain ⟨valid,kept,live⟩ := AssemblyLisp.assembly_pairlis_valid source invariant.valid
    (SectorLisp.X86.ptr_in_heap_old parametersBound) (SectorLisp.X86.ptr_in_heap_old argumentsBound)
    (SectorLisp.X86.ptr_in_heap_old pre.environmentBound)
  exact frontier.mono kept.1

theorem fullImage_source_collect_frontier {image : Image} {input : AssemblyConcrete.RuntimeEvalState}
    {mark next : Nat} {heap : Heap} {root relocated : Ptr}
    (staticBound : image.initialHeap.size≤mark)
    (source : AssemblyLisp.CarFirstHeapCollect mark input.eval.data.heap input.eval.data.next root heap next relocated) :
    FullImageSourceFrontier image (AssemblyConcrete.runtimeCollect input heap next) := by
  obtain ⟨tree,copied,represented,copy,heapResult,nextResult,rootResult⟩ := AssemblyLisp.car_first_heap_collect_result source
  change image.initialHeap.size≤next
  rw [nextResult];omega
end SlispCompiler.Correctness
