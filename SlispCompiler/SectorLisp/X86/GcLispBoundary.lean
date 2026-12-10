import SectorLisp.X86.GcMoveSetup
import SectorLisp.LogicalGc

namespace SectorLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The executable logical copier selects the exact car-first allocation
identities allowed by the heap-aware language collection relation. -/
theorem copy_logical_car_first {src : Heap} {mark fuel h next p r}
    (hr : copy src mark fuel h next p = some r) :
    LogicalGc src mark h next p r := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at hr
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at hr
      cases hr
      exact .atom h next s
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at hr
        cases hr
        exact .old h next a ha
      · cases hc : src a with
        | none => simp [copy, ha, hc] at hr
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at hr
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at hr
            | some rq =>
              by_cases hf : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos hf,
                  Option.some.injEq] at hr
                cases hr
                exact .carFirst (by omega) hc (ih hp) (ih hq)
              · simp [copy, ha, hc, hp, hq, hf] at hr

/-- Successful copy derives ordered allocation and a live result from the
initial logical allocation order. These output facts are not assumed by the
machine-to-Lisp boundary. -/
theorem copy_heap_ordered {src : Heap} {mark fuel h next p r}
    (hr : copy src mark fuel h next p = some r)
    (ordered : HeapOrdered h) (order : mark ≤ next) :
    HeapOrdered r.heap ∧ OldPtr r.next r.root := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at hr
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at hr
      cases hr
      exact ⟨ordered, trivial⟩
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at hr
        cases hr
        exact ⟨ordered, by change a < next; omega⟩
      · cases hc : src a with
        | none => simp [copy, ha, hc] at hr
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at hr
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at hr
            | some rq =>
              by_cases hf : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos hf,
                  Option.some.injEq] at hr
                cases hr
                have monotoneP := C.copy_next_mono hp
                have monotoneQ := C.copy_next_mono hq
                obtain ⟨orderedP, rootP⟩ := ih hp ordered order
                obtain ⟨orderedQ, rootQ⟩ := ih hq orderedP (by omega)
                refine ⟨heapOrdered_write orderedQ (oldPtr_mono monotoneQ rootP) rootQ, ?_⟩
                change rq.next < rq.next + 1
                omega
              · simp [copy, ha, hc, hp, hq, hf] at hr

end SectorLisp

namespace SectorLisp.X86

/-- The relocation boundary returns to the heap-aware Lisp layer with both
exact heap/pointer identities and its represented Lisp value. The recursive
machine theorem must derive the copier run and the staged entry premises;
this theorem proves only the actual eight-instruction move continuation. -/
theorem gc_move_lisp_boundary {src : Heap} {mark base count fuel : Nat}
    {p : Ptr} {v : Value} {r : CopyResult} {st : State}
    (copyRun : copy src mark fuel src base p = some r)
    (next : r.next = base + count)
    (value : Represents src p v)
    (sourceOrdered : HeapOrdered src)
    (heap : StagedHeap st r.heap mark base (base + count))
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 455)
    (cs : st.segments .cs = 0x7c0) (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (forward : st.flags.direction = false)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark)
    (stack : (st.regs .sp).toNat + 3 < 32768)
    (result : st.regs .ax = encodeGcPtr mark base r.root) :
    C.HeapCollect mark src base p (C.compactHeap r.heap mark base count)
      (mark + count) (mapPtr (C.renumber mark base) r.root) ∧
    Steps 8 st (gcMove4 (gcMovePrep4 st)) ∧
    MachineHeap (gcMove4 (gcMovePrep4 st)) (C.compactHeap r.heap mark base count) (mark + count) ∧
    (gcMove4 (gcMovePrep4 st)).regs .ax = encodePtr (mapPtr (C.renumber mark base) r.root) ∧
    Represents (C.compactHeap r.heap mark base count) (mapPtr (C.renumber mark base) r.root) v := by
  have sourceClosed := heapOrdered_oldClosed sourceOrdered mark
  have ordered := (copy_heap_ordered copyRun sourceOrdered heap.order).1
  have closed := heapOrdered_oldClosed ordered mark
  obtain ⟨trace, machine, returned, environment, outSp, outAx⟩ :=
    gc_move_tail_refines heap closed loaded entry cs es ss forward si dx stack
  have countEq : r.next - base = count := by rw [next]; omega
  have logical : C.HeapCollect mark src base p (C.compactHeap r.heap mark base count)
      (mark + count) (mapPtr (C.renumber mark base) r.root) := by
    simpa only [countEq] using C.HeapCollect.run (copy_logical_car_first copyRun)
  have tree := C.copy_region_represents sourceClosed heap.order copyRun value
  rw [countEq] at tree
  exact ⟨logical, trace, machine, outAx.trans result,
    C.compactHeap_represents heap.order ordered tree⟩

end SectorLisp.X86

#print axioms SectorLisp.copy_logical_car_first
#print axioms SectorLisp.X86.gc_move_lisp_boundary

#print axioms SectorLisp.copy_heap_ordered
