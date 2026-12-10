import SectorLisp.X86.RuntimeGc

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Actual continuation after the car call returns. The saved source cdr is
popped, the returned mapped car is saved, and the cdr call installs IP=320. -/
def gcCdr1 (st : State) := execute (.pop .di) 1 st
def gcCdr2 (st : State) := execute (.push (.reg .ax)) 1 (gcCdr1 st)
def gcCdr3 (st : State) := execute (.callRelative (BitVec.ofNat 16 0xfff0)) 3 (gcCdr2 st)

private theorem gc_cdr_window_pop :
    decode ((List.range 6).map (fun i => binaryByte (315+i))) = some (.pop .di,1) := by decide
private theorem gc_cdr_window_push :
    decode ((List.range 6).map (fun i => binaryByte (316+i))) = some (.push (.reg .ax),1) := by decide
private theorem gc_cdr_window_call :
    decode ((List.range 6).map (fun i => binaryByte (317+i))) =
      some (.callRelative (BitVec.ofNat 16 0xfff0),3) := by decide

private theorem word_add_sub_cancel (x y : Word) : x+y-y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

macro "gc_cdr_simp" : tactic => `(tactic| simp [gcCdr1, gcCdr2, gcCdr3,
  execute, setReg, setIp, storeWord, setMemory, readOperand, BitVec.add_assoc, word_add_sub_cancel])

/-- Pure endpoint facts. The loaded-code trace is proved separately. -/
theorem gc_cdr_regs (st : State) (r : Reg) : (gcCdr3 st).regs r =
    match r with
    | .di => loadWord st .ss (st.regs .sp)
    | .sp => st.regs .sp - BitVec.ofNat 16 2
    | _ => st.regs r := by
  cases r <;> gc_cdr_simp

theorem gc_cdr_segments (st : State) : (gcCdr3 st).segments = st.segments := rfl

/-- After the recursive car has returned, only two more bounded stack stores
are needed. The upper bound also reserves the parent return word. -/
structure GcCdrResources (st : State) : Prop where
  cs : st.segments .cs = 0x7c0
  ss : st.segments .ss = 0x7c0
  lower : 514 ≤ (st.regs .sp).toNat
  upper : (st.regs .sp).toNat + 3 < 32768

private theorem gc_cdr_push_layout {st : State} (resources : GcCdrResources st) :
    StackWordLayout (gcCdr1 st) ((gcCdr1 st).regs .sp - BitVec.ofNat 16 2) := by
  have sp : (gcCdr1 st).regs .sp - BitVec.ofNat 16 2 = st.regs .sp := by gc_cdr_simp
  rw [sp]
  exact ⟨resources.cs, resources.ss, by have := resources.lower; omega,
    by have := resources.upper; omega⟩

private theorem gc_cdr_call_layout {st : State} (resources : GcCdrResources st) :
    StackWordLayout (gcCdr2 st) ((gcCdr2 st).regs .sp - BitVec.ofNat 16 2) := by
  have sp : (gcCdr2 st).regs .sp = st.regs .sp := by gc_cdr_simp
  rw [sp]
  have layout : StackWordLayout st (st.regs .sp - BitVec.ofNat 16 2) :=
    stack_decrement_layout resources.cs resources.ss 2 resources.lower (by have := resources.upper; omega)
  exact ⟨layout.cs,layout.ss,layout.lower,layout.upper⟩

/-- Three genuine fetched transitions under the post-READ executable prefix.
The result's DI is the input saved cdr word; no recursive correctness is assumed. -/
theorem gc_cdr_runtime {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 315) (resources : GcCdrResources st) :
    Steps 3 st (gcCdr3 st) ∧ StagedHeap (gcCdr3 st) h mark base next ∧
    RuntimeCodeLoaded (gcCdr3 st) ∧ (gcCdr3 st).ip = 304 := by
  have ip1 : (gcCdr1 st).ip = 316 := by
    change st.ip + 1 = 316; rw [entry]; rfl
  have ip2 : (gcCdr2 st).ip = 317 := by
    change (gcCdr1 st).ip + 1 = 317; rw [ip1]; rfl
  have ip3 : (gcCdr3 st).ip = 304 := by
    change (gcCdr2 st).ip + 3 + BitVec.ofNat 16 0xfff0 = 304
    rw [ip2]; rfl
  have h1 : StagedHeap (gcCdr1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have l1 : RuntimeCodeLoaded (gcCdr1 st) := loaded
  have h2 : StagedHeap (gcCdr2 st) h mark base next :=
    push_stagedHeap h1 (gc_cdr_push_layout resources) (.reg .ax) 1
  have l2 : RuntimeCodeLoaded (gcCdr2 st) :=
    push_runtime_loaded l1 (gc_cdr_push_layout resources) (.reg .ax) 1
  have h3 := call_stagedHeap h2 (gc_cdr_call_layout resources) (BitVec.ofNat 16 0xfff0) 3
  have l3 := call_runtime_loaded l2 (gc_cdr_call_layout resources) (BitVec.ofNat 16 0xfff0) 3
  exact ⟨.succ (step_runtime_loaded loaded 315 entry (by decide) gc_cdr_window_pop)
    (.succ (step_runtime_loaded l1 316 ip1 (by decide) gc_cdr_window_push)
      (.succ (step_runtime_loaded l2 317 ip2 (by decide) gc_cdr_window_call) (.zero _))), h3, l3, ip3⟩

/-- The two stored values follow from the actual PUSH and CALL actions. -/
theorem gc_cdr_memory (st : State) (entry : st.ip = 315) :
    (gcCdr3 st).memory =
      write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp)) (st.regs .ax))
        (physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 2)) 320 := by
  gc_cdr_simp
  rw [entry, show (315 : Word)+BitVec.ofNat 16 5=BitVec.ofNat 16 320 from by decide]


/-- The cdr call's return word and the saved mapped car are consequences of
its two stores. The next recursive call may rely on these input facts. -/
theorem gc_cdr_saved_words {st : State} (entry : st.ip = 315)
    (resources : GcCdrResources st) :
    loadWord (gcCdr3 st) .ss ((gcCdr3 st).regs .sp) = 320 ∧
    loadWord (gcCdr3 st) .ss (st.regs .sp) = st.regs .ax := by
  have lower := resources.lower
  have upper := resources.upper
  have dec := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have apart : WordApart (physical (st.segments .ss) (st.regs .sp))
      (physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 2)) := by
    apply wordApart_symm
    apply wordApart_of_lt
    · rw [resources.ss, physical_boot_toNat, dec]; omega
    · rw [resources.ss, physical_boot_toNat]; omega
    · rw [resources.ss, physical_boot_toNat, physical_boot_toNat, dec]; omega
  have sp := gc_cdr_regs st .sp
  change read16 (gcCdr3 st).memory (physical ((gcCdr3 st).segments .ss) ((gcCdr3 st).regs .sp)) = 320 ∧
    read16 (gcCdr3 st).memory (physical ((gcCdr3 st).segments .ss) (st.regs .sp)) = st.regs .ax
  rw [gc_cdr_segments, sp, gc_cdr_memory st entry]
  refine ⟨write16_at _ _ _, ?_⟩
  rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2]
  exact write16_at _ _ _

/-- Every caller byte strictly above the current saved-cdr word survives the
continuation. The recursive contract will compose this with child frames. -/
theorem gc_cdr_upper_byte {st : State} (entry : st.ip = 315)
    (resources : GcCdrResources st) {p : Address}
    (above : 31744 + (st.regs .sp).toNat + 1 < p.toNat) :
    (gcCdr3 st).memory p = st.memory p := by
  have lower := resources.lower
  have upper := resources.upper
  have dec := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have stack : StackWordLayout st (st.regs .sp) :=
    ⟨resources.cs, resources.ss, by omega, by omega⟩
  have stackDec : StackWordLayout st (st.regs .sp - BitVec.ofNat 16 2) :=
    stack_decrement_layout resources.cs resources.ss 2 resources.lower (by omega)
  have first : p ≠ physical (st.segments .ss) (st.regs .sp) := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [resources.ss, physical_boot_toNat] at n
    omega
  have firstNext : p ≠ physical (st.segments .ss) (st.regs .sp) + 1 := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [address_next_toNat (stack_word_bounds stack).2, resources.ss, physical_boot_toNat] at n
    omega
  have second : p ≠ physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 2) := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [resources.ss, physical_boot_toNat, dec] at n
    omega
  have secondNext : p ≠ physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 2) + 1 := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [address_next_toNat (stack_word_bounds stackDec).2, resources.ss, physical_boot_toNat, dec] at n
    omega
  rw [gc_cdr_memory st entry, write16_frame second secondNext, write16_frame first firstNext]


/-- The staged domain gives all-address freshness, including cells beyond the
immediate Cons slot. This supplies the executable copier's allocation premise. -/
theorem stagedHeap_freshFrom {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) : FreshFrom h next := by
  intro a lower
  cases cell : h a with
  | none => rfl
  | some pair =>
    rcases pair with ⟨p,q⟩
    have bound := heap.domain a p q cell
    omega

/-- Old source agreement and scratch-child bounds jointly close the retained
logical region. No physical C word layout is used. -/
theorem stagedHeap_regionClosed {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (closed : OldClosed h mark) :
    C.RegionClosed h mark base next := by
  intro a p q allowed cell
  change a < mark ∨ (base ≤ a ∧ a < next) at allowed
  rcases allowed with old | scratch
  · have children := closed a p q old cell
    constructor
    · cases p with
      | atom => trivial
      | cell b => exact Or.inl children.1
    · cases q with
      | atom => trivial
      | cell b => exact Or.inl children.2
  · exact heap.scratchChildren a p q scratch.1 cell

/-- Fixed-source agreement is carried through recursive copying, including
source garbage in [mark,base). Original source bytes are not renumbered early. -/
theorem source_closed_of_agreement {src h : Heap} {mark base : Nat}
    (order : mark ≤ base) (closed : OldClosed src mark) (agree : OldAgree src h base) :
    OldClosed h mark := by
  intro a p q old cell
  apply closed a p q old
  rw [← agree a (by omega)]
  exact cell

/-- Every successful logical copying run preserves the entire original source
prefix, rather than only cells below mark. Allocation monotonicity is derived
from the copier's recursive result before proving each write frame. -/
theorem copy_source_prefix_frame {src h : Heap} {mark base next fuel : Nat} {p : Ptr} {r : CopyResult}
    (run : copy src mark fuel h next p = some r)
    (closed : C.RegionClosed h mark base next) (order : mark ≤ base) (lower : base ≤ next) :
    ∀ a, a < base → r.heap a = h a := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at run
      cases run
      intro a old
      rfl
    | cell a =>
      by_cases old : a < mark
      · simp only [copy, if_pos old, Option.some.injEq] at run
        cases run
        intro b hb
        rfl
      · cases source : src a with
        | none => simp [copy, old, source] at run
        | some pair =>
          rcases pair with ⟨p,q⟩
          cases car : copy src mark fuel h next p with
          | none => simp [copy, old, source, car] at run
          | some rp =>
            cases cdr : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, old, source, car, cdr] at run
            | some rq =>
              by_cases fresh : rq.heap rq.next = none ∧ mark ≤ rq.next
              · have carRegion := C.copy_region_invariant car closed order lower
                have carLower := carRegion.1
                have cdrRegion := C.copy_region_invariant cdr carRegion.2.1 order (by omega)
                have cdrLower := cdrRegion.1
                have carFrame := ih car closed lower
                have cdrFrame := ih cdr carRegion.2.1 (by omega)
                simp only [copy, if_neg old, source, car, cdr, if_pos fresh, Option.some.injEq] at run
                cases run
                intro b oldb
                have apart : b ≠ rq.next := by omega
                change write rq.heap rq.next (rp.root,rq.root) b = h b
                simp only [write, if_neg apart]
                exact (cdrFrame b oldb).trans (carFrame b oldb)
              · simp [copy, old, source, car, cdr, fresh] at run

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_cdr_regs
#print axioms SectorLisp.X86.gc_cdr_segments
#print axioms SectorLisp.X86.gc_cdr_runtime
#print axioms SectorLisp.X86.gc_cdr_memory

#print axioms SectorLisp.X86.gc_cdr_saved_words
#print axioms SectorLisp.X86.gc_cdr_upper_byte

#print axioms SectorLisp.X86.stagedHeap_freshFrom
#print axioms SectorLisp.X86.stagedHeap_regionClosed
#print axioms SectorLisp.X86.source_closed_of_agreement
#print axioms SectorLisp.X86.copy_source_prefix_frame
