import SlispCompiler.Correctness.FullImageFreshGcOwnedInduction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A represented source value and explicit finite resources construct both
logical copy success and legal full-image GC execution. The resulting logical
heap represents the same value; no abstract or machine success history is an
input. Entry, static-image frontier and numeric resources remain explicit. -/
theorem fullImageGc_represented_execution
    {text : String} {image : Image} {src h : Heap}
    {mark base next : Nat} {root : Ptr} {value : Value}
    {st : State} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (sourceChildren : ∀ cell p q, src cell = some (p,q) →
      PtrInHeap base p ∧ PtrInHeap base q)
    (closed : OldClosed src mark)
    (represented : Represents src root value)
    (agree : OldAgree src h base)
    (entry : FullImageGcRecursiveEntry image st h mark base next root returnIp)
    (bx : st.regs .bx=2) (si : st.regs .si=encodeCell base)
    (direction : st.flags.direction=false)
    (stackBudget : FullImageGcRecursiveStackBudget (value.depth+1) st)
    (heapBudget : next+value.cells+1<8192)
    (staticBound : image.initialHeap.size ≤ base) :
    ∃ r out steps,
      copy src mark (value.depth+1) h next root = some r ∧
      FullImageGcRecursiveOwnedPost image st out r.heap mark base next r.next
        steps r.root ∧
      Represents r.heap r.root value := by
  have order : mark ≤ next := by
    have := entry.staged.order
    have := entry.staged.lower
    omega
  obtain ⟨r,run,nextLower,nextUpper,fresh⟩ :=
    copy_complete represented (stagedHeap_freshFrom entry.staged) order
      (show value.depth<value.depth+1 by omega)
  obtain ⟨out,steps,post⟩ := fullImageGcMachineRefinesWithFinish compiled
    (value.depth+1) sourceChildren closed run agree entry bx si direction
    stackBudget (by omega) entry.dataBytes (by omega) staticBound
  have oldAgree : OldAgree src h mark := by
    intro a below
    exact agree a (by have := entry.staged.order; omega)
  exact ⟨r,out,steps,run,post,copy_preserves closed run oldAgree represented⟩

#print axioms SlispCompiler.Correctness.fullImageGc_represented_execution
end SlispCompiler.Correctness
