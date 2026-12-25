import SectorLispWasm.RepairedGcHeapInvariant
import SectorLispWasm.PrimitiveCostConcrete

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- The original partial atomic map contains only atoms. This property is
established for the initialized source image, rather than presumed for an
arbitrary map or inferred from a later machine execution. -/
def AtomicAtoms (st : AssemblyLisp.EvalState) : Prop :=
  ∀ symbol p q, st.atomicFields symbol=some (p,q) →
    ∃ a b, p=.atom a ∧ q=.atom b

set_option maxRecDepth 4096 in
theorem initialized_atomic_atoms (world : X86.BiosWorld) :
    AtomicAtoms (InitialSource.state world) := by
  intro symbol p q found
  change InitialSource.atomicFields symbol=some (p,q) at found
  have fields:=InitialSource.atomic_fields_iff symbol p q
  obtain ⟨_,_,_,hp,hq⟩:=fields.mp found
  exact ⟨_,_,hp,hq⟩

/-- Both branches of the actual evaluator fetch return live children. The
atomic branch uses the initialized-map property; the cell branch uses the
complete heap invariant. No post-fetch representation is assumed. -/
theorem evaluator_fetch_live {st : AssemblyLisp.EvalState}
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    {pointer p q : Ptr} (found : AssemblyLisp.fetch st pointer=some (p,q)) :
    OldPtr st.data.next p ∧ OldPtr st.data.next q := by
  cases pointer with
  | atom symbol =>
    obtain ⟨a,b,rfl,rfl⟩:=atoms symbol p q found
    exact ⟨True.intro,True.intro⟩
  | cell address =>
    have children:=fields_live valid found
    exact ⟨children.2.1,children.2.2⟩

/-- Every finite READ derivation preserves the partial atomic map, without
width bounds, a cost certificate, or a machine successor as a premise. -/
theorem read_atomic_fields (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  refine AssemblyReader.Read.rec
    (motive_1:=fun st out _ _ _=>out.eval.atomicFields=st.eval.atomicFields)
    (motive_2:=fun _ st out _ _ _=>out.eval.atomicFields=st.eval.atomicFields)
    (motive_3:=fun st out _ _ _=>out.eval.atomicFields=st.eval.atomicFields)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih; exact ih
  · intro st token opening nonempty; rfl
  · intro st out value events child ih; exact ih
  · intro st result parsed closing; rfl
  · intro st result headState tailState head tail headEvents tailEvents parsed closing
      headSource tailSource ihHead ihTail
    exact ihTail.trans ihHead

theorem ptr_in_heap_live {next : Nat} {p : Ptr} (bound : X86.PtrInHeap next p) :
    OldPtr next p := by
  cases p with
  | atom symbol => exact True.intro
  | cell address => exact bound

/-- Concrete original READ derives heap validity, result liveness, monotone
allocation, preservation of every old cell, and the unchanged atomic map.
Its metadata witness is used only to recover the finite source derivation;
this theorem does not assert physical metadata coherence. -/
theorem primitive_read_heap (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : (originalPrimitiveEffects metadata).read st arguments first environment out result events)
    (valid : HeapInvariant st.data.heap st.data.next) :
    HeapInvariant out.data.heap out.data.next ∧ OldPtr out.data.next result ∧
    Extends st.data.heap out.data.heap ∧ st.data.next≤out.data.next ∧
    out.atomicFields=st.atomicFields := by
  obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
  have readerValid : HeapInvariant reader.eval.data.heap reader.eval.data.next := by
    rw [initial]; exact valid
  obtain ⟨after,live,extension,order⟩:=read_invariant browserReaderContext read readerValid
  have atomic:=read_atomic_fields browserReaderContext read
  have finalFacts : HeapInvariant final.eval.data.heap final.eval.data.next ∧
      OldPtr final.eval.data.next result ∧ Extends reader.eval.data.heap final.eval.data.heap ∧
      reader.eval.data.next≤final.eval.data.next ∧ final.eval.atomicFields=reader.eval.atomicFields :=
    ⟨after,live,extension,order,atomic⟩
  simpa only [initial,finalEq] using finalFacts

/-- PRINT's finite typed source interface preserves the complete heap and
atomic map, and its actual returned pointer is live. This uses the interface's
raw-AX bound, and does not replace PRINT's return value with NIL. -/
theorem primitive_print_heap (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : (originalPrimitiveEffects metadata).print st arguments first environment out result events)
    (valid : HeapInvariant st.data.heap st.data.next) :
    HeapInvariant out.data.heap out.data.next ∧ OldPtr out.data.next result ∧
    Extends st.data.heap out.data.heap ∧ st.data.next≤out.data.next ∧
    out.atomicFields=st.atomicFields := by
  obtain ⟨names,spelling,print⟩:=source
  obtain ⟨dataEq,atomicEq,_,_⟩:=AssemblyPrinter.print_builtin_frame print
  obtain ⟨registers,requests,execution,returned,bounded,output,eventEq⟩:=print
  rw [dataEq]
  exact ⟨valid,ptr_in_heap_live bounded,extends_refl _,Nat.le_refl _,atomicEq⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_atomic_atoms
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.evaluator_fetch_live
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_atomic_fields
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_read_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_print_heap
