import SlispCompiler.Correctness.FullImageFreshGcChildRepresentation

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

/-- Semantic facts shared by every recursive child.  `sourceBound` is the
missing bridge which turns the staged relation's source-only closure into the
global source-heap premise used by the existing fuel induction. -/
structure FullImageGcInductionInvariants
    (semantic : AssemblyConcrete.RuntimeEvalState) (st : State)
    (mark base : Nat) : Prop where
  sourceBound : ∀ cell car cdr,
    semantic.eval.data.heap cell = some (car,cdr) → cell < base
  ordered : HeapOrdered semantic.eval.data.heap
  si : st.regs .si = encodeCell base

theorem FullImageGcInductionInvariants.sourceChildren
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st entryState : State} {mark base next returnIp : Nat} {root : Ptr}
    (inv : FullImageGcInductionInvariants semantic st mark base)
    (entry : FullImageGcRecursiveEntry image entryState semantic.eval.data.heap
      mark base next root returnIp) :
    ∀ cell car cdr, semantic.eval.data.heap cell = some (car,cdr) →
      PtrInHeap base car ∧ PtrInHeap base cdr := by
  intro cell car cdr defined
  exact entry.staged.sourceChildren cell car cdr
    (inv.sourceBound cell car cdr defined) defined

theorem FullImageGcInductionInvariants.closed
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {mark base : Nat}
    (inv : FullImageGcInductionInvariants semantic st mark base) :
    OldClosed semantic.eval.data.heap mark :=
  heapOrdered_oldClosed inv.ordered mark

/-- First owner contract for transporting a fresh recursive child through the
patched offset-304 wrapper to raw308.  The finite eight-step route is not a
termination assumption.  The fields expose exactly what is not derivable from
the current parent precondition: the child `FullImageGcDiPre` (notably its
decremented stack-room contract), the staged frame, and the next child value. -/
structure FullImageFreshGcChildTransport (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState)
    (child landed : State) (limit reserve mark base next b : Nat)
    (environment p car cdr : Ptr) (carValue : Value) : Prop where
  route : ArchitectureCore.Steps 8 child landed
  landedIp : landed.ip = BitVec.ofNat 16 308
  procedure : FullImageGcDiPre image semantic landed limit reserve environment p
  staged : StagedHeap landed semantic.eval.data.heap mark base next
  markWord : landed.regs .dx = encodeCell mark
  candidateCell : p = .cell b
  source : semantic.eval.data.heap b = some (car,cdr)
  inSource : b < base
  newCell : mark ≤ b
  carRepresents : Represents semantic.eval.data.heap car carValue
  carStackBudget : 512 + 4 * (carValue.depth+1) + 4 ≤ (landed.regs .sp).toNat
  carHeapBudget : next + carValue.cells < 8192
  sp : landed.regs .sp = child.regs .sp

theorem FullImageFreshGcChildTransport.toChildPre
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {child landed : State} {limit reserve mark base next b : Nat}
    {environment p car cdr : Ptr} {carValue : Value}
    (transport : FullImageFreshGcChildTransport image semantic child landed
      limit reserve mark base next b environment p car cdr carValue) :
    FullImageFreshGcChildPre image semantic landed limit reserve mark base next
      b environment p car cdr carValue :=
  ⟨⟨transport.procedure,transport.staged,transport.markWord,
      transport.candidateCell,transport.source,transport.inSource,
      transport.newCell⟩,
    transport.carRepresents,transport.carStackBudget,transport.carHeapBudget⟩

/-- One fresh recursive layer: after the actual full-image fresh route, the
raw308 push/MOV/CALL prefix reaches the car child and the generalized machine
interface returns its post.  The successful abstract run is constructed from
`Represents` by r29; no recursive execution history is postulated. -/
theorem fullImage_first_fresh_recursive_layer
    {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState}
    {child landed : State} {limit reserve mark base next b : Nat}
    {environment p car cdr : Ptr} {carValue : Value}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageFreshGcChildTransport image semantic child landed
      limit reserve mark base next b environment p car cdr carValue)
    (inv : FullImageGcInductionInvariants semantic landed mark base)
    (childRecursiveBudget : FullImageGcRecursiveStackBudget
      (carValue.depth+1)
      (gcFresh312After (gcFresh310After (gcFresh308After landed))))
    (refines : FullImageGcMachineRefines image) :
    let grandchild := gcFresh312After (gcFresh310After (gcFresh308After landed))
    ∃ r out steps,
      ArchitectureCore.Steps 8 child landed ∧
      ArchitectureCore.Steps 3 landed grandchild ∧
      copy semantic.eval.data.heap mark (carValue.depth+1)
        semantic.eval.data.heap next car = some r ∧
      FullImageGcRecursivePost image grandchild out r.heap mark base next
        r.next steps r.root := by
  dsimp only
  let pre := transport.toChildPre
  have reached := pre.toFullImageFreshGcPre.first_recursive_entry
    compiled transport.landedIp
  have sourceChildren := inv.sourceChildren reached.2
  obtain ⟨r,out,steps,prefixSteps,run,post⟩ :=
    pre.first_recursive_body_post compiled transport.landedIp
      sourceChildren inv.closed inv.si childRecursiveBudget refines
  exact ⟨r,out,steps,transport.route,prefixSteps,run,post⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageGcInductionInvariants.sourceChildren
#print axioms SlispCompiler.Correctness.FullImageGcInductionInvariants.closed
#print axioms SlispCompiler.Correctness.FullImageFreshGcChildTransport.toChildPre
#print axioms SlispCompiler.Correctness.fullImage_first_fresh_recursive_layer
