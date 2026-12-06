import SectorLisp.X86.GcOutsideCompose

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide
private theorem word_four : (4 : Word) = BitVec.ofNat 16 4 := by decide

/-- The immutable GC convention survives the actual car-call prefix. -/
theorem GcEnvironment.afterEnter {st : State} {mark base : Nat}
    (env : GcEnvironment st mark base)
    (test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    GcEnvironment (gcEnter5 st) mark base := by
  have segments := gc_enter_segment_frame test
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [segments]; exact env.cs
  · rw [segments]; exact env.ss
  · rw [gc_enter_reg_frame test .bx (by decide) (by decide)]; exact env.bx
  · rw [gc_enter_reg_frame test .si (by decide) (by decide)]; exact env.si
  · rw [gc_enter_reg_frame test .dx (by decide) (by decide)]; exact env.dx

/-- The three actual cdr-call instructions preserve the immutable convention. -/
theorem GcEnvironment.afterCdr {st : State} {mark base : Nat}
    (env : GcEnvironment st mark base) : GcEnvironment (gcCdr3 st) mark base := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gc_cdr_segments]; exact env.cs
  · rw [gc_cdr_segments]; exact env.ss
  · simpa only [gc_cdr_regs] using env.bx
  · simpa only [gc_cdr_regs] using env.si
  · simpa only [gc_cdr_regs] using env.dx

/-- Two genuine byte frames reconstruct any caller word above the cdr
continuation's two stores. No summarized recursive return is assumed. -/
theorem gc_cdr_caller_word {st : State} (entry : st.ip = 315)
    (resources : GcCdrResources st) {offset : Word}
    (above : (st.regs .sp).toNat + 2 ≤ offset.toNat)
    (upper : offset.toNat + 1 < 32768) :
    loadWord (gcCdr3 st) .ss offset = loadWord st .ss offset := by
  let p := physical (st.segments .ss) offset
  have point : p.toNat = 31744 + offset.toNat := by
    change (physical (st.segments .ss) offset).toNat = _
    rw [resources.ss, physical_boot_toNat]
  have next : (p+1).toNat = p.toNat+1 := address_next_toNat (by omega)
  change read16 (gcCdr3 st).memory (physical ((gcCdr3 st).segments .ss) offset) = read16 st.memory p
  rw [gc_cdr_segments]
  change read16 (gcCdr3 st).memory p = read16 st.memory p
  unfold read16
  rw [gc_cdr_stack_frame entry resources (p := p) (Or.inr (by omega)),
    gc_cdr_stack_frame entry resources (p := p+1) (Or.inr (by omega))]

/-- The finishing CALL has a valid Cons stack/heap layout derived from the
actual POP and CALL actions and the explicit input resources. -/
theorem gc_finish_cons_layout {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (resources : GcCdrResources st)
    (bx : st.regs .bx = 2) (room : next + 1 < 8192) :
    ConsLayout (gcFinish2 st) := by
  have stage1 : StagedHeap (gcFinish1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have sp1 : (gcFinish1 st).regs .sp - BitVec.ofNat 16 2 = st.regs .sp := by
    change (st.regs .sp + 2) - BitVec.ofNat 16 2 = st.regs .sp
    rw [word_two]
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have stack1 : StackWordLayout (gcFinish1 st) ((gcFinish1 st).regs .sp - BitVec.ofNat 16 2) := by
    rw [sp1]
    exact ⟨resources.cs, resources.ss, by have := resources.lower; omega,
      by have := resources.upper; omega⟩
  have stage2 : StagedHeap (gcFinish2 st) h mark base next :=
    call_stagedHeap stage1 stack1 (BitVec.ofNat 16 0xffac) 3
  apply stagedHeap_cons_layout stage2 room
  · exact resources.cs
  · exact resources.ss
  · simpa [gc_finish_entry_regs] using bx
  · simpa [gc_finish_entry_regs] using
      (show 512 ≤ (st.regs .sp).toNat from by have := resources.lower; omega)
  · simpa [gc_finish_entry_regs] using
      (show (st.regs .sp).toNat + 1 < 32768 from by have := resources.upper; omega)

/-- Every successful bounded car-first copier run is implemented by the real
recursive GC machine instructions. Fuel supplies a conservative stack bound;
capacity of the exact final result supplies every intermediate heap bound.
The only recursive machine postconditions are derived by the fuel induction. -/
theorem gc_machine_copy_refines {src : Heap} {mark base fuel : Nat}
    (sourceChildren : ∀ a u v, src a = some (u,v) → PtrInHeap base u ∧ PtrInHeap base v)
    (closed : OldClosed src mark)
    {h : Heap} {next : Nat} {p : Ptr} {r : CopyResult}
    (copyRun : copy src mark fuel h next p = some r)
    (agree : OldAgree src h base)
    {st : State} (heap : StagedHeap st h mark base next)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (env : GcEnvironment st mark base)
    (root : st.regs .di = encodePtr p) (bound : PtrInHeap base p)
    (stack : 512 + 4 * fuel ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 1 < 32768)
    (capacity : r.next < 8192) :
    ∃ out steps, GcPost st out mark base next fuel r steps := by
  induction fuel generalizing h next p r st with
  | zero => simp [copy] at copyRun
  | succ fuel ih =>
    cases p with
    | atom symbol =>
      simp only [copy, Option.some.injEq] at copyRun
      cases copyRun
      exact ⟨gcStop4 st, 4, gc_old_runtime_post heap loaded entry bound trivial root env.dx⟩
    | cell a =>
      by_cases old : a < mark
      · simp only [copy, if_pos old, Option.some.injEq] at copyRun
        cases copyRun
        exact ⟨gcStop4 st, 4, gc_old_runtime_post heap loaded entry bound old root env.dx⟩
      · cases source : src a with
        | none => simp [copy, old, source] at copyRun
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          cases carRun : copy src mark fuel h next car with
          | none => simp [copy, old, source, carRun] at copyRun
          | some rp =>
            cases cdrRun : copy src mark fuel rp.heap rp.next cdr with
            | none => simp [copy, old, source, carRun, cdrRun] at copyRun
            | some rq =>
              by_cases fresh : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg old, source, carRun, cdrRun, if_pos fresh,
                  Option.some.injEq] at copyRun
                cases copyRun
                have baseBound : base < 8192 := by have := heap.lower; have := heap.capacity; omega
                have inSource : a < base := bound
                have newCell : mark ≤ a := by omega
                have cell : h a = some (car,cdr) := by rw [agree a inSource]; exact source
                have children := sourceChildren a car cdr source
                have test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat := by
                  rw [root, env.dx]
                  intro less
                  have retained := (gc_unsigned_test baseBound heap.order bound).1 less
                  change a < mark at retained
                  omega
                have resources : GcFrameResources st :=
                  ⟨env.cs, env.ss, env.bx, by omega, stackUpper⟩
                obtain ⟨enterSteps, enterHeap, enterCode, enterIp, enterCar, enterSp⟩ :=
                  gc_enter_runtime_car heap loaded entry resources cell inSource newCell root env.dx
                let child := gcEnter5 st
                have envChild : GcEnvironment child mark base := env.afterEnter test
                have childSp : child.regs .sp = st.regs .sp - BitVec.ofNat 16 4 := by
                  simpa only [word_four] using enterSp
                have childNat : (child.regs .sp).toNat = (st.regs .sp).toNat - 4 := by
                  rw [childSp, word_decrement_toNat (st.regs .sp) 4 (by omega)]
                have carLower := C.copy_next_mono carRun
                have cdrLower := C.copy_next_mono cdrRun
                obtain ⟨afterCar, carSteps, carPost⟩ := ih carRun agree enterHeap enterCode enterIp
                  envChild enterCar children.1 (by rw [childNat]; omega)
                  (by rw [childNat]; omega) (by change rq.next+1 < 8192 at capacity; omega)
                have envCar := envChild.afterPost carPost
                have carSp : afterCar.regs .sp = st.regs .sp - BitVec.ofNat 16 2 := by
                  rw [carPost.sp, childSp, word_two]
                  exact gc_child_return_sp (by omega) stackUpper
                have carNat : (afterCar.regs .sp).toNat = (st.regs .sp).toNat - 2 := by
                  rw [carSp, word_decrement_toNat (st.regs .sp) 2 (by omega)]
                have carResources : GcCdrResources afterCar :=
                  ⟨envCar.cs, envCar.ss, by rw [carNat]; omega, by rw [carNat]; omega⟩
                obtain ⟨childReturn, savedCdr, parentReturn⟩ :=
                  gc_enter_saved_words heap entry resources cell inSource newCell root env.dx
                have carIp : afterCar.ip = 315 := carPost.returned.trans childReturn
                have cdrWord : loadWord afterCar .ss (afterCar.regs .sp) = encodePtr cdr := by
                  rw [carSp, gc_post_caller_word carPost envChild.ss
                    (offset := st.regs .sp - BitVec.ofNat 16 2)
                    (by rw [childNat, word_decrement_toNat (st.regs .sp) 2 (by omega)]; omega)
                    (by rw [word_decrement_toNat (st.regs .sp) 2 (by omega)]; omega)]
                  simpa only [word_two] using savedCdr
                have parentCarWord : loadWord afterCar .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) :=
                  (gc_post_caller_word carPost envChild.ss (offset := st.regs .sp)
                    (by rw [childNat]; omega) stackUpper).trans parentReturn
                obtain ⟨continueSteps, continueHeap, continueCode, continueIp⟩ :=
                  gc_cdr_runtime carPost.heap carPost.code carIp carResources
                let childCdr := gcCdr3 afterCar
                have envCdr : GcEnvironment childCdr mark base := envCar.afterCdr
                have cdrInput : childCdr.regs .di = encodePtr cdr := (gc_cdr_regs afterCar .di).trans cdrWord
                have cdrSp : childCdr.regs .sp = st.regs .sp - BitVec.ofNat 16 4 := by
                  rw [gc_cdr_regs, carSp]
                  apply BitVec.eq_of_toNat_eq
                  have sBound := (st.regs .sp).isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                have cdrNat : (childCdr.regs .sp).toNat = (st.regs .sp).toNat - 4 := by
                  rw [cdrSp, word_decrement_toNat (st.regs .sp) 4 (by omega)]
                have initialClosed : OldClosed h mark := source_closed_of_agreement heap.order closed agree
                have initialRegion := stagedHeap_regionClosed heap initialClosed
                have sourcePrefix := copy_source_prefix_frame carRun initialRegion heap.order heap.lower
                have carAgreement : OldAgree src rp.heap base := by
                  intro b oldb
                  exact (sourcePrefix b oldb).trans (agree b oldb)
                obtain ⟨afterCdr, cdrSteps, cdrPost⟩ := ih cdrRun carAgreement continueHeap continueCode continueIp
                  envCdr cdrInput children.2 (by rw [cdrNat]; omega)
                  (by rw [cdrNat]; omega) (by change rq.next+1 < 8192 at capacity; omega)
                have envFinish := envCdr.afterPost cdrPost
                have finishSp : afterCdr.regs .sp = st.regs .sp - BitVec.ofNat 16 2 := by
                  rw [cdrPost.sp, cdrSp, word_two]
                  exact gc_child_return_sp (by omega) stackUpper
                have finishNat : (afterCdr.regs .sp).toNat = (st.regs .sp).toNat - 2 := by
                  rw [finishSp, word_decrement_toNat (st.regs .sp) 2 (by omega)]
                have finishResources : GcCdrResources afterCdr :=
                  ⟨envFinish.cs, envFinish.ss, by rw [finishNat]; omega, by rw [finishNat]; omega⟩
                obtain ⟨cdrReturn, savedCar⟩ := gc_cdr_saved_words carIp carResources
                have finishIp : afterCdr.ip = 320 := cdrPost.returned.trans cdrReturn
                have finishCar : loadWord afterCdr .ss (afterCdr.regs .sp) = encodeGcPtr mark base rp.root := by
                  have same : afterCdr.regs .sp = afterCar.regs .sp := finishSp.trans carSp.symm
                  rw [same, gc_post_caller_word cdrPost envCdr.ss (offset := afterCar.regs .sp)
                    (by rw [cdrNat, carNat]; omega) (by rw [carNat]; omega)]
                  exact savedCar.trans carPost.root
                have room : rq.next + 1 < 8192 := capacity
                have layout := gc_finish_cons_layout cdrPost.heap finishResources envFinish.bx room
                obtain ⟨finishSteps, finishHeap, finishCode, finishRoot⟩ :=
                  gc_finish_runtime cdrPost.heap cdrPost.code finishIp finishResources envFinish.bx room
                    finishCar cdrPost.root (ptrInHeap_mono cdrLower carPost.rootBound) cdrPost.rootBound
                    (C.allowed_mono cdrLower carPost.rootAllowed) cdrPost.rootAllowed envFinish.si envFinish.dx
                have parentCdrWord : loadWord childCdr .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) :=
                  (gc_cdr_caller_word carIp carResources (offset := st.regs .sp)
                    (by rw [carNat]; omega) stackUpper).trans parentCarWord
                have parentFinishWord : loadWord afterCdr .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) :=
                  (gc_post_caller_word cdrPost envCdr.ss (offset := st.regs .sp)
                    (by rw [cdrNat]; omega) stackUpper).trans parentCdrWord
                have finishReturnOffset : afterCdr.regs .sp + BitVec.ofNat 16 2 = st.regs .sp := by
                  rw [finishSp]
                  apply BitVec.eq_of_toNat_eq
                  have sBound := (st.regs .sp).isLt
                  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                let out := gcFinish11 afterCdr
                refine ⟨out, ((5+carSteps)+3+cdrSteps)+11, ?_⟩
                refine ⟨(((enterSteps.append carPost.trace).append continueSteps).append cdrPost.trace).append finishSteps,
                  ?_, finishHeap, finishCode, finishRoot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · change next ≤ rq.next + 1
                  omega
                · change rq.next < rq.next + 1
                  omega
                · change rq.next < mark ∨ (base ≤ rq.next ∧ rq.next < rq.next+1)
                  exact Or.inr ⟨by have := heap.lower; omega, by omega⟩
                · rw [gc_finish_regs, finishSp, word_two, word_four]
                  apply BitVec.eq_of_toNat_eq
                  have sBound := (st.regs .sp).isLt
                  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                · have returned := gc_finish_return finishIp finishResources layout
                  rw [finishReturnOffset] at returned
                  exact returned.trans parentFinishWord
                · intro reg ax di sp cx
                  have inCdr := cdrPost.registers reg ax di sp cx
                  have inCar := carPost.registers reg ax di sp cx
                  have inEnter := gc_enter_reg_frame test reg di sp
                  have finishFrame : out.regs reg = afterCdr.regs reg := by
                    change (gcFinish11 afterCdr).regs reg = afterCdr.regs reg
                    cases reg <;> simp only [gc_finish_regs] <;> contradiction
                  have continueFrame : childCdr.regs reg = afterCar.regs reg := by
                    change (gcCdr3 afterCar).regs reg = afterCar.regs reg
                    cases reg <;> simp only [gc_cdr_regs] <;> contradiction
                  exact finishFrame.trans (inCdr.trans (continueFrame.trans (inCar.trans inEnter)))
                · have finishSegments : out.segments = afterCdr.segments := rfl
                  exact finishSegments.trans (cdrPost.segments.trans
                    ((gc_cdr_segments afterCar).trans (carPost.segments.trans (gc_enter_segment_frame test))))
                · exact (gc_finish_direction afterCdr).trans (cdrPost.direction.trans
                    ((gc_cdr_direction afterCar).trans (carPost.direction.trans (gc_enter_direction test))))
                · intro address outside
                  have finishOutside := gc_outside_finish (st := st) (finish := afterCdr)
                    (initialNext := next) (allocated := rq.next) (finalNext := rq.next+1)
                    (depth := fuel+1) (p := address)
                    (by rw [finishNat]; omega)
                    (by rw [cdrPost.heap.frontier, encodeCell_toNat cdrPost.heap.capacity])
                    (by omega) (by omega) stackUpper (by omega) (by omega) outside
                  have finishFrame := gc_finish_interval_frame finishIp finishResources layout
                    finishOutside.1 finishOutside.2
                  have cdrOutside := gc_outside_child (st := st) (child := childCdr)
                    (initialNext := next) (childInitial := rp.next) (finalNext := rq.next+1)
                    (childFinal := rq.next) (depth := fuel+1) (childDepth := fuel) (p := address)
                    (by rw [cdrNat]; omega) (by omega) (by omega) carLower (by omega) outside
                  have cdrFrame := cdrPost.outsideBytes address cdrOutside
                  have continueOutside := gc_outside_cdr (st := st) (continuation := afterCar)
                    (p := address) (by rw [carNat]; omega) (by omega) (by omega) stackUpper outside
                  have continueFrame := gc_cdr_stack_frame carIp carResources continueOutside
                  have carOutside := gc_outside_child (st := st) (child := child)
                    (initialNext := next) (childInitial := next) (finalNext := rq.next+1)
                    (childFinal := rp.next) (depth := fuel+1) (childDepth := fuel) (p := address)
                    (by rw [childNat]; omega) (by omega) (by omega) (Nat.le_refl _) (by omega) outside
                  have carFrame := carPost.outsideBytes address carOutside
                  have enterOutside := gc_outside_enter (st := st) (p := address)
                    (by omega) (by omega) stackUpper outside
                  have enterFrame := gc_enter_stack_frame heap entry resources cell inSource newCell root env.dx enterOutside
                  exact finishFrame.trans (cdrFrame.trans (continueFrame.trans (carFrame.trans enterFrame)))
              · simp [copy, old, source, carRun, cdrRun, fresh] at copyRun

/-- A finite Lisp value plus explicit stack and heap budgets produces an
actual successful recursive GC execution. Copier existence, intermediate
capacity, and source closure are derived from the initial represented heap.
The depth-plus-one fuel bound is deliberately conservative. -/
theorem gc_machine_value_refines {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (ordered : HeapOrdered src)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (env : GcEnvironment st mark base)
    (root : st.regs .di = encodePtr p) (bound : PtrInHeap base p)
    (stack : 512 + 4 * (v.depth + 1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 1 < 32768)
    (capacity : base + v.cells < 8192) :
    ∃ r out steps,
      copy src mark (v.depth + 1) src base p = some r ∧
      GcPost st out mark base base (v.depth + 1) r steps ∧
      base ≤ r.next ∧ r.next ≤ base + v.cells := by
  have stage := initial_stagedHeap heap order
  obtain ⟨r, copied, lower, upper, fresh⟩ := copy_complete value
    (stagedHeap_freshFrom stage) order (show v.depth < v.depth+1 from by omega)
  obtain ⟨out, steps, post⟩ := gc_machine_copy_refines heap.children
    (heapOrdered_oldClosed ordered mark) copied (fun _ _ => rfl)
    stage loaded entry env root bound stack stackUpper (by omega)
  exact ⟨r, out, steps, copied, post, lower, upper⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.GcEnvironment.afterEnter
#print axioms SectorLisp.X86.GcEnvironment.afterCdr
#print axioms SectorLisp.X86.gc_cdr_caller_word
#print axioms SectorLisp.X86.gc_finish_cons_layout
#print axioms SectorLisp.X86.gc_machine_copy_refines

#print axioms SectorLisp.X86.gc_machine_value_refines
