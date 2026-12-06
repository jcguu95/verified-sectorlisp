import SectorLisp.X86.Gc
import SectorLisp.HeapCompact

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A returned GC pointer names the eventual compacted cell; its bytes still
reside at the original scratch index until the forward byte move. -/
def encodeGcPtr (mark base : Nat) (p : Ptr) : Word :=
  encodePtr (mapPtr (C.renumber mark base) p)

theorem encodeGcPtr_old {mark base : Nat} {p : Ptr} (old : OldPtr mark p) :
    encodeGcPtr mark base p = encodePtr p := by
  cases p with
  | atom s => rfl
  | cell a => simp [encodeGcPtr, mapPtr, C.renumber_old mark base a old]

theorem mapped_ptr_bound {mark base next : Nat} (order : mark ≤ base)
    (lower : base ≤ next) {p : Ptr} (bound : PtrInHeap next p)
    (allowed : C.Allowed mark base next p) :
    PtrInHeap (mark + (next - base)) (mapPtr (C.renumber mark base) p) := by
  cases p with
  | atom s => exact bound
  | cell a =>
    change a < mark ∨ (base ≤ a ∧ a < next) at allowed
    change C.renumber mark base a < mark + (next - base)
    unfold C.renumber
    split <;> omega

/-- Original source cells retain unadjusted field pointers. Only scratch cells
at or above base contain pointers preadjusted to their eventual destinations.
The discarded source interval [mark,base) is deliberately retained during GC. -/
structure StagedHeap (st : State) (h : Heap) (mark base next : Nat) : Prop where
  order : mark ≤ base
  lower : base ≤ next
  ds : st.segments .ds = 0x7c0
  capacity : next < 8192
  frontier : st.regs .cx = encodeCell next
  domain : ∀ a p q, h a = some (p,q) → a < next
  children : ∀ a p q, h a = some (p,q) → PtrInHeap next p ∧ PtrInHeap next q
  sourceChildren : ∀ a p q, a < base → h a = some (p,q) →
    PtrInHeap base p ∧ PtrInHeap base q
  scratchChildren : ∀ a p q, base ≤ a → h a = some (p,q) →
    C.Allowed mark base next p ∧ C.Allowed mark base next q
  encoded : ∀ a p q, h a = some (p,q) →
    if a < base then MachineCell st (encodeCell a) (encodePtr p) (encodePtr q)
    else MachineCell st (encodeCell a) (encodeGcPtr mark base p) (encodeGcPtr mark base q)

theorem initial_stagedHeap {st : State} {h : Heap} {mark base : Nat}
    (heap : MachineHeap st h base) (order : mark ≤ base) :
    StagedHeap st h mark base base := by
  refine ⟨order, Nat.le_refl _, heap.ds, heap.capacity, heap.frontier,
    heap.domain, heap.children, ?_, ?_, ?_⟩
  · intro a p q _ hc; exact heap.children a p q hc
  · intro a p q lower hc
    have := heap.domain a p q hc
    omega
  · intro a p q hc
    simp only [if_pos (heap.domain a p q hc)]
    exact heap.encoded a p q hc

theorem stagedHeap_fresh {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) : h next = none := by
  cases hc : h next with
  | none => rfl
  | some pair =>
    rcases pair with ⟨p,q⟩
    have := heap.domain next p q hc
    omega

/-- Return/ALU instructions preserve this relation when memory, DS and CX do. -/
theorem stagedHeap_frame {st out : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (ds : out.segments .ds = st.segments .ds)
    (memory : out.memory = st.memory) (cx : out.regs .cx = st.regs .cx) :
    StagedHeap out h mark base next := by
  refine ⟨heap.order, heap.lower, ds.trans heap.ds, heap.capacity,
    cx.trans heap.frontier, heap.domain, heap.children, heap.sourceChildren,
    heap.scratchChildren, ?_⟩
  intro a p q hc
  have fields := heap.encoded a p q hc
  simpa only [MachineCell, loadWord, memory, ds] using fields

theorem stagedHeap_cons_layout {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (room : next + 1 < 8192)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (bx : st.regs .bx = 2) (stackLow : 512 ≤ (st.regs .sp).toNat)
    (stackHigh : (st.regs .sp).toNat + 1 < 32768) : ConsLayout st := by
  have frontier : (st.regs .cx).toNat = 32768 + 4 * next := by
    rw [heap.frontier, encodeCell_toNat heap.capacity]
  exact ⟨cs, heap.ds, ss, bx, by omega, by omega, stackLow, stackHigh⟩

/-- Actual Cons writes the mapped child words at the physical scratch frontier;
all source and prior scratch fields remain unchanged. -/
theorem cons_stagedHeap {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (layout : ConsLayout st)
    (room : next + 1 < 8192) {p q : Ptr}
    (car : st.regs .di = encodeGcPtr mark base p)
    (cdr : st.regs .ax = encodeGcPtr mark base q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q)
    (ap : C.Allowed mark base next p) (aq : C.Allowed mark base next q) :
    StagedHeap (cons6 st) (write h next (p,q)) mark base (next + 1) := by
  refine ⟨heap.order, by have := heap.lower; omega, heap.ds, room, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cons6_regs, heap.frontier, encodeCell_succ]
  · intro a u v hc
    by_cases same : a = next
    · omega
    · simp only [write, if_neg same] at hc
      have := heap.domain a u v hc
      omega
  · intro a u v hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      exact ⟨ptrInHeap_mono (by omega) hp, ptrInHeap_mono (by omega) hq⟩
    · simp only [write, if_neg same] at hc
      have children := heap.children a u v hc
      exact ⟨ptrInHeap_mono (by omega) children.1, ptrInHeap_mono (by omega) children.2⟩
  · intro a u v old hc
    have ne : a ≠ next := by have := heap.lower; omega
    exact heap.sourceChildren a u v old (by simpa [write, ne] using hc)
  · intro a u v lower hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      exact ⟨C.allowed_mono (by omega) ap, C.allowed_mono (by omega) aq⟩
    · simp only [write, if_neg same] at hc
      have children := heap.scratchChildren a u v lower hc
      exact ⟨C.allowed_mono (by omega) children.1, C.allowed_mono (by omega) children.2⟩
  · intro a u v hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      have lower : ¬ next < base := by have := heap.lower; omega
      simp only [if_neg lower]
      have fields := cons_machine_cell layout
      rw [heap.frontier, car, cdr] at fields
      exact fields
    · simp only [write, if_neg same] at hc
      have old := heap.domain a u v hc
      have carFrame : loadWord (cons6 st) .ds (encodeCell a) = loadWord st .ds (encodeCell a) := by
        simpa using cons_old_field layout heap.frontier heap.capacity old 0 (by decide)
      have cdrFrame : loadWord (cons6 st) .ds (encodeCell a + 2) = loadWord st .ds (encodeCell a + 2) := by
        simpa using cons_old_field layout heap.frontier heap.capacity old 2 (by decide)
      have fields := heap.encoded a u v hc
      simpa only [MachineCell, carFrame, cdrFrame] using fields

/-- SUB AX,SI followed by ADD AX,DX computes the eventual destination offset,
without treating a wrapped sixteen-bit word as an unbounded integer. -/
theorem gc_adjust_pointer {mark base next : Nat} (order : mark ≤ base)
    (lower : base ≤ next) (capacity : next < 8192) :
    encodeCell next - encodeCell base + encodeCell mark =
      encodeGcPtr mark base (.cell next) := by
  apply BitVec.eq_of_toNat_eq
  have baseBound : base < 8192 := by omega
  have markBound : mark < 8192 := by omega
  have targetBound : mark + (next - base) < 8192 := by omega
  have notOld : ¬ next < mark := by omega
  simp only [encodeGcPtr, mapPtr, encodePtr, C.renumber, if_neg notOld]
  rw [BitVec.toNat_add, BitVec.toNat_sub,
    encodeCell_toNat capacity, encodeCell_toNat baseBound,
    encodeCell_toNat markBound, encodeCell_toNat targetBound]
  omega

def gcAdjust1 (st : State) := execute (.alu .sub (.reg .ax) (.reg .si)) 2 st
def gcAdjust2 (st : State) := execute (.alu .add (.reg .ax) (.reg .dx)) 2 (gcAdjust1 st)
def gcAdjust3 (st : State) := execute .ret 1 (gcAdjust2 st)

theorem gc_window_sub : decode ((List.range 6).map (fun i => binaryByte (324 + i))) =
    some (.alu .sub (.reg .ax) (.reg .si), 2) := by decide

theorem gc_window_add : decode ((List.range 6).map (fun i => binaryByte (326 + i))) =
    some (.alu .add (.reg .ax) (.reg .dx), 2) := by decide

theorem gc_window_ret : decode ((List.range 6).map (fun i => binaryByte (328 + i))) =
    some (.ret, 1) := by decide

theorem gc_adjust_steps {st : State} (loaded : CodeLoaded st) (entry : st.ip = 324) :
    Steps 3 st (gcAdjust3 st) := by
  have ip1 : (gcAdjust1 st).ip = 326 := by
    change st.ip + 2 = 326; rw [entry]; rfl
  have ip2 : (gcAdjust2 st).ip = 328 := by
    change (gcAdjust1 st).ip + 2 = 328; rw [ip1]; rfl
  have l1 : CodeLoaded (gcAdjust1 st) := loaded
  have l2 : CodeLoaded (gcAdjust2 st) := l1
  exact .succ (step_loaded loaded 324 entry (by decide) gc_window_sub)
    (.succ (step_loaded l1 326 ip1 (by decide) gc_window_add)
      (.succ (step_loaded l2 328 ip2 (by decide) gc_window_ret) (.zero _)))

theorem gc_adjust_regs (st : State) (r : Reg) :
    (gcAdjust3 st).regs r = match r with
      | .ax => st.regs .ax - st.regs .si + st.regs .dx
      | .sp => st.regs .sp + 2
      | _ => st.regs r := by
  cases r <;> simp [gcAdjust3, gcAdjust2, gcAdjust1, execute, readOperand,
    writeOperand, aluResult, setIp, setReg, setFlags]

theorem gc_adjust_memory (st : State) : (gcAdjust3 st).memory = st.memory := rfl

theorem gc_adjust_segments (st : State) : (gcAdjust3 st).segments = st.segments := rfl

theorem gc_adjust_return (st : State) :
    (gcAdjust3 st).ip = loadWord st .ss (st.regs .sp) := rfl

/-- The real adjustment/return tail preserves staged fields and returns the
renumbered Lisp pointer. Recursive GC must establish this tail's input state. -/
theorem gc_adjust_staged {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : CodeLoaded st) (entry : st.ip = 324)
    {a : Nat} (lower : base ≤ a) (bound : a < next)
    (root : st.regs .ax = encodeCell a) (si : st.regs .si = encodeCell base)
    (dx : st.regs .dx = encodeCell mark) :
    Steps 3 st (gcAdjust3 st) ∧ StagedHeap (gcAdjust3 st) h mark base next ∧
    (gcAdjust3 st).regs .ax = encodeGcPtr mark base (.cell a) ∧
    (gcAdjust3 st).ip = loadWord st .ss (st.regs .sp) := by
  refine ⟨gc_adjust_steps loaded entry,
    stagedHeap_frame heap rfl (gc_adjust_memory st) (gc_adjust_regs st .cx), ?_,
    gc_adjust_return st⟩
  rw [gc_adjust_regs, root, si, dx]
  exact gc_adjust_pointer heap.order lower (by have := heap.capacity; omega)

/-- Stopping recursive calls also preserve the staged heap. Their input pointer
is still an unadjusted source atom/old cell; it equals its mapped output word. -/
theorem gc_old_staged {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : CodeLoaded st) (entry : st.ip = 304)
    {p : Ptr} (bound : PtrInHeap base p) (old : OldPtr mark p)
    (root : st.regs .di = encodePtr p) (dx : st.regs .dx = encodeCell mark) :
    Steps 4 st (gcStop4 st) ∧ StagedHeap (gcStop4 st) h mark base next ∧
    (gcStop4 st).regs .ax = encodeGcPtr mark base p := by
  have capacity : base < 8192 := by have := heap.capacity; have := heap.lower; omega
  have test : (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root, dx]
    exact (gc_unsigned_test capacity heap.order bound).2 old
  refine ⟨gc_stop_steps loaded entry test,
    stagedHeap_frame heap (congrFun (gc_stop_segments test) .ds)
      (gc_stop_memory test) (gc_stop_registers test .cx), ?_⟩
  rw [gc_stop_registers test .ax, root, encodeGcPtr_old old]

end SectorLisp.X86

#print axioms SectorLisp.X86.encodeGcPtr_old
#print axioms SectorLisp.X86.mapped_ptr_bound
#print axioms SectorLisp.X86.initial_stagedHeap
#print axioms SectorLisp.X86.stagedHeap_fresh
#print axioms SectorLisp.X86.stagedHeap_frame
#print axioms SectorLisp.X86.stagedHeap_cons_layout
#print axioms SectorLisp.X86.cons_stagedHeap
#print axioms SectorLisp.X86.gc_adjust_pointer
#print axioms SectorLisp.X86.gc_window_sub
#print axioms SectorLisp.X86.gc_window_add
#print axioms SectorLisp.X86.gc_window_ret
#print axioms SectorLisp.X86.gc_adjust_steps
#print axioms SectorLisp.X86.gc_adjust_regs
#print axioms SectorLisp.X86.gc_adjust_memory
#print axioms SectorLisp.X86.gc_adjust_segments
#print axioms SectorLisp.X86.gc_adjust_return
#print axioms SectorLisp.X86.gc_adjust_staged
#print axioms SectorLisp.X86.gc_old_staged
