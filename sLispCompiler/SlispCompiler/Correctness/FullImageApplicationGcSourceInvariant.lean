import SlispCompiler.Correctness.FullImageApplicationGcSource

/- Source-only application invariants are independent of GC's local policy
adequacy and capacity. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem fullImage_application_gc_source_invariant
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {machine : SectorLisp.X86.State}
    {limit reserve address : Nat} {function arguments localEnvironment values result : Ptr}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    (pre : FullImageCallPre image input machine limit reserve localEnvironment)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (expressionBound : SectorLisp.X86.PtrInHeap input.eval.data.next (.cell address))
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (sequenced : AssemblyConcrete.Evlis reader printer input arguments localEnvironment middle values firstEvents)
    (applied : AssemblyConcrete.Apply reader printer middle function values localEnvironment current result secondEvents) :
    SectorLisp.X86.RuntimeRecursiveInvariant current ∧ Lisp.Keeps input.eval.data current.eval.data ∧
    OldPtr current.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow input.eval.data.next current.eval ∧
    (∃ tree, Represents current.eval.data.heap result tree) := by
  obtain ⟨valid,kept,rootLive,_,environmentLive,atomic,tree,represented⟩ :=
    AssemblyConcrete.application_pre_gc_invariant cell sequenced applied invariant.valid
      (SectorLisp.X86.ptr_in_heap_old expressionBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound)
      (Nat.le_refl _) (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have names := Nat.le_trans (AssemblyConcrete.evlis_name_frame sequenced).1 (AssemblyConcrete.apply_name_frame applied).1
  have fields := (AssemblyConcrete.apply_atomic_fields applied).trans (AssemblyConcrete.evlis_atomic_fields sequenced)
  exact ⟨SectorLisp.X86.runtime_recursive_invariant_transport invariant valid names fields,kept,rootLive,atomic,tree,represented⟩

/-- The old source capacity inequality does not by itself imply the extra
cell required by the current full-image GC theorem. This is an arithmetic
interface obstruction; no reachable machine failure is asserted. -/
theorem fullImage_gc_capacity_extra_cell_not_implied :
    ∃ next cells : Nat,next+cells<8192 ∧ ¬ (next+cells+1<8192) := by
  exact ⟨8190,1,by decide,by decide⟩

end SlispCompiler.Correctness
