import SectorLisp.X86.GcFinish
import SectorLisp.X86.CoreStackPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Stack arithmetic and layouts are derived locally from actual POP/PUSH
and the existing caller bounds. No private helper is imported as an oracle. -/
private theorem prefix_word_add_sub_cancel (x y : Word) : x+y-y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

private theorem prefix_sp_add_two_nat (sp : Word) (upper : sp.toNat+2<65536) :
    (sp+2).toNat=sp.toNat+2 := by
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_add,two]
  omega

private theorem stack_prefix_cdr_push_layout {st : State} (resources : GcCdrResources st) :
    StackWordLayout (gcCdr1 st) ((gcCdr1 st).regs .sp-BitVec.ofNat 16 2) := by
  have sp : (gcCdr1 st).regs .sp-BitVec.ofNat 16 2=st.regs .sp := by
    change ((st.regs .sp)+2)-2=st.regs .sp
    exact prefix_word_add_sub_cancel _ _
  rw [sp]
  exact ⟨resources.cs,resources.ss,by have h := resources.lower; omega,by have h := resources.upper; omega⟩

private theorem stack_prefix_cdr_call_layout {st : State} (resources : GcCdrResources st) :
    StackWordLayout (gcCdr2 st) ((gcCdr2 st).regs .sp-BitVec.ofNat 16 2) := by
  have sp : (gcCdr2 st).regs .sp=st.regs .sp := by
    change ((st.regs .sp)+2)-2=st.regs .sp
    exact prefix_word_add_sub_cancel _ _
  rw [sp]
  have layout : StackWordLayout st (st.regs .sp-BitVec.ofNat 16 2) :=
    stack_decrement_layout resources.cs resources.ss 2 resources.lower (by have h := resources.upper; omega)
  exact ⟨layout.cs,layout.ss,layout.lower,layout.upper⟩

/-- Real Cons inputs keep the allocation SP until its final RET. -/
theorem cons_stack_prefix {st : State} (loaded : RuntimeCodeLoaded st) (ip : st.ip = 240)
    (space : ConsSpace st) : CoreStackPrefix (st.regs .sp).toNat 6 st (cons6 st) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cons_runtime_loaded loaded space
  have ip1 : (cons1 st).ip = 242 := by x86_cons_simp; rw [ip]; rfl
  have ip2 : (cons2 st).ip = 244 := by x86_cons_simp; rw [ip]; rfl
  have ip3 : (cons3 st).ip = 246 := by x86_cons_simp; rw [ip]; rfl
  have ip4 : (cons4 st).ip = 249 := by x86_cons_simp; rw [ip]; rfl
  have ip5 : (cons5 st).ip = 250 := by x86_cons_simp; rw [ip]; rfl
  have s0 := step_runtime_loaded loaded 240 ip (by decide) cons_window_0
  have s1 := step_runtime_loaded l1 242 ip1 (by decide) cons_window_1
  have s2 := step_runtime_loaded l2 244 ip2 (by decide) cons_window_2
  have s3 := step_runtime_loaded l3 246 ip3 (by decide) cons_window_3
  have s4 := step_runtime_loaded l4 249 ip4 (by decide) cons_window_4
  have s5 := step_runtime_loaded l5 250 ip5 (by decide) cons_window_5
  have sp1 : (cons1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (cons2 st).regs .sp=st.regs .sp := rfl
  have sp3 : (cons3 st).regs .sp=st.regs .sp := rfl
  have sp4 : (cons4 st).regs .sp=st.regs .sp := rfl
  have sp5 : (cons5 st).regs .sp=st.regs .sp := rfl
  exact .succ (Nat.le_refl _) s0 (.succ (by change ((cons1 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp1]; exact Nat.le_refl _) s1 (.succ (by change ((cons2 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp2]; exact Nat.le_refl _) s2 (.succ (by change ((cons3 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp3]; exact Nat.le_refl _) s3 (.succ (by change ((cons4 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp4]; exact Nat.le_refl _) s4 (.succ (by change ((cons5 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp5]; exact Nat.le_refl _) s5 (.zero _))))))

/-- SUB/ADD adjust AX only; RET is the final step that raises SP. -/
theorem gc_adjust_stack_prefix {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 324) :
    CoreStackPrefix (st.regs .sp).toNat 3 st (gcAdjust3 st) := by
  have ip1 : (gcAdjust1 st).ip = 326 := by
    change st.ip + 2 = 326; rw [entry]; rfl
  have ip2 : (gcAdjust2 st).ip = 328 := by
    change (gcAdjust1 st).ip + 2 = 328; rw [ip1]; rfl
  have l1 : RuntimeCodeLoaded (gcAdjust1 st) := loaded
  have l2 : RuntimeCodeLoaded (gcAdjust2 st) := l1
  have sp1 : (gcAdjust1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcAdjust2 st).regs .sp=st.regs .sp := rfl
  exact .succ (Nat.le_refl _) (step_runtime_loaded loaded 324 entry (by decide) gc_window_sub)
    (.succ (by change ((gcAdjust1 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp1]; exact Nat.le_refl _)
      (step_runtime_loaded l1 326 ip1 (by decide) gc_window_add)
      (.succ (by change ((gcAdjust2 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp2]; exact Nat.le_refl _)
        (step_runtime_loaded l2 328 ip2 (by decide) gc_window_ret) (.zero _)))

/-- POP cdr raises SP by two, PUSH mapped car returns it to input SP and
CALL lowers it again. Every instruction input is at most input SP+2. -/
theorem gc_cdr_stack_prefix {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 315) (resources : GcCdrResources st) :
    CoreStackPrefix ((st.regs .sp).toNat+2) 3 st (gcCdr3 st) ∧ StagedHeap (gcCdr3 st) h mark base next ∧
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
    push_stagedHeap h1 (stack_prefix_cdr_push_layout resources) (.reg .ax) 1
  have l2 : RuntimeCodeLoaded (gcCdr2 st) :=
    push_runtime_loaded l1 (stack_prefix_cdr_push_layout resources) (.reg .ax) 1
  have h3 := call_stagedHeap h2 (stack_prefix_cdr_call_layout resources) (BitVec.ofNat 16 0xfff0) 3
  have l3 := call_runtime_loaded l2 (stack_prefix_cdr_call_layout resources) (BitVec.ofNat 16 0xfff0) 3
  have sp1 : (gcCdr1 st).regs .sp=st.regs .sp+2 := rfl
  have sp1Nat : ((gcCdr1 st).regs .sp).toNat = (st.regs .sp).toNat+2 := by
    rw [sp1]
    exact prefix_sp_add_two_nat _ (by have h := resources.upper; omega)
  have sp2 : (gcCdr2 st).regs .sp=st.regs .sp := by
    change ((st.regs .sp)+2)-2=st.regs .sp
    exact prefix_word_add_sub_cancel _ _
  exact ⟨.succ (by omega) (step_runtime_loaded loaded 315 entry (by decide) (by decide))
    (.succ (by change ((gcCdr1 st).regs .sp).toNat ≤ (st.regs .sp).toNat+2; rw [sp1Nat]; exact Nat.le_refl _)
      (step_runtime_loaded l1 316 ip1 (by decide) (by decide))
      (.succ (by change ((gcCdr2 st).regs .sp).toNat ≤ (st.regs .sp).toNat+2; rw [sp2]; omega) (step_runtime_loaded l2 317 ip2 (by decide) (by decide)) (.zero _))),h3,l3,ip3⟩

/-- The complete real POP/CALL/Cons/adjust/RET path bounds every instruction
input by input SP+2, including the intermediate Cons return. Its old heap,
code and mapped-root posts are retained. Only the final GC RET crosses this
ceiling under the caller bounds; recursive composition remains separate. -/
theorem gc_finish_stack_prefix {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 320) (resources : GcCdrResources st) (bx : st.regs .bx = 2)
    (room : next+1 < 8192) {p q : Ptr}
    (car : loadWord st .ss (st.regs .sp) = encodeGcPtr mark base p)
    (cdr : st.regs .ax = encodeGcPtr mark base q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q)
    (ap : C.Allowed mark base next p) (aq : C.Allowed mark base next q)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark) :
    CoreStackPrefix ((st.regs .sp).toNat+2) 11 st (gcFinish11 st) ∧
    StagedHeap (gcFinish11 st) (write h next (p,q)) mark base (next+1) ∧
    RuntimeCodeLoaded (gcFinish11 st) ∧
    (gcFinish11 st).regs .ax = encodeGcPtr mark base (.cell next) := by
  have ip1 : (gcFinish1 st).ip = 321 := by
    change st.ip+1=321; rw [entry]; rfl
  have ip2 : (gcFinish2 st).ip = 240 := by
    change (gcFinish1 st).ip+3+BitVec.ofNat 16 0xffac=240; rw [ip1]; rfl
  have stage1 : StagedHeap (gcFinish1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have code1 : RuntimeCodeLoaded (gcFinish1 st) := loaded
  have sp1 : (gcFinish1 st).regs .sp - BitVec.ofNat 16 2 = st.regs .sp := by
    change ((st.regs .sp)+2)-2=st.regs .sp
    exact prefix_word_add_sub_cancel _ _
  have stack1 : StackWordLayout (gcFinish1 st) ((gcFinish1 st).regs .sp-BitVec.ofNat 16 2) := by
    rw [sp1]
    exact ⟨resources.cs, resources.ss, by have := resources.lower; omega, by have := resources.upper; omega⟩
  have stage2 : StagedHeap (gcFinish2 st) h mark base next :=
    call_stagedHeap stage1 stack1 (BitVec.ofNat 16 0xffac) 3
  have code2 : RuntimeCodeLoaded (gcFinish2 st) := call_runtime_loaded code1 stack1 (BitVec.ofNat 16 0xffac) 3
  have reg2 := gc_finish_entry_regs st
  have layout : ConsLayout (gcFinish2 st) := by
    apply stagedHeap_cons_layout stage2 room
    · exact resources.cs
    · exact resources.ss
    · simpa [gc_finish_entry_regs] using bx
    · simpa [gc_finish_entry_regs] using (show 512 ≤ (st.regs .sp).toNat from by have := resources.lower; omega)
    · simpa [gc_finish_entry_regs] using (show (st.regs .sp).toNat+1 < 32768 from by have := resources.upper; omega)
  have space := cons_space_of_layout layout
  have car2 : (gcFinish2 st).regs .di = encodeGcPtr mark base p := (reg2 .di).trans car
  have cdr2 : (gcFinish2 st).regs .ax = encodeGcPtr mark base q := (reg2 .ax).trans cdr
  have stage8 := cons_stagedHeap stage2 layout room car2 cdr2 hp hq ap aq
  have code8 : RuntimeCodeLoaded (gcFinish8 st) := (cons_runtime_loaded code2 space).2.2.2.2.2
  have ip8 : (gcFinish8 st).ip = 324 := by
    have callword : loadWord (gcFinish2 st) .ss ((gcFinish2 st).regs .sp) = 324 := by
      change read16 (write16 (gcFinish1 st).memory
        (physical ((gcFinish1 st).segments .ss) ((gcFinish1 st).regs .sp-BitVec.ofNat 16 2))
        ((gcFinish1 st).ip+3)) (physical ((gcFinish1 st).segments .ss) ((gcFinish1 st).regs .sp-BitVec.ofNat 16 2))=324
      rw [write16_at, ip1]; rfl
    exact (cons_return space).trans callword
  have poppedSp : (gcFinish1 st).regs .sp=st.regs .sp+2 := rfl
  have poppedNat : ((gcFinish1 st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [poppedSp]
    exact prefix_sp_add_two_nat _ (by have h := resources.upper; omega)
  have callSp : (gcFinish2 st).regs .sp=st.regs .sp := by simpa [gc_finish_entry_regs]
  have afterConsSp : (gcFinish8 st).regs .sp=st.regs .sp+2 := by
    simp [gcFinish8,cons6_regs,gc_finish_entry_regs]
  have afterConsNat : ((gcFinish8 st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [afterConsSp]
    exact prefix_sp_add_two_nat _ (by have h := resources.upper; omega)
  have phaseSteps : CoreStackPrefix ((st.regs .sp).toNat+2) 2 st (gcFinish2 st) :=
    .succ (by omega) (step_runtime_loaded loaded 320 entry (by decide) (by decide))
      (.succ (by change ((gcFinish1 st).regs .sp).toNat ≤ (st.regs .sp).toNat+2; rw [poppedNat]; exact Nat.le_refl _)
        (step_runtime_loaded code1 321 ip1 (by decide) (by decide)) (.zero _))
  have consSteps := (cons_stack_prefix code2 ip2 space).weaken
    (show ((gcFinish2 st).regs .sp).toNat≤(st.regs .sp).toNat+2 from by rw [callSp]; omega)
  have adjustSteps := (gc_adjust_stack_prefix code8 ip8).weaken
    (show ((gcFinish8 st).regs .sp).toNat≤(st.regs .sp).toNat+2 from
      by simpa only [afterConsNat] using Nat.le_refl ((st.regs .sp).toNat+2))
  have joined := (phaseSteps.append consSteps).append adjustSteps
  refine ⟨joined, stagedHeap_frame stage8 rfl rfl (gc_adjust_regs _ .cx), code8, ?_⟩
  simpa [gcFinish11, gcFinish8, gc_adjust_regs, cons6_regs,
    gc_finish_entry_regs, heap.frontier, si, dx] using
    gc_adjust_pointer heap.order heap.lower heap.capacity


end SectorLisp.X86

#print axioms SectorLisp.X86.cons_stack_prefix
#print axioms SectorLisp.X86.gc_adjust_stack_prefix
#print axioms SectorLisp.X86.gc_cdr_stack_prefix
#print axioms SectorLisp.X86.gc_finish_stack_prefix
