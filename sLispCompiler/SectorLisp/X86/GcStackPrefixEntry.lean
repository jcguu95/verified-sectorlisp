import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.CoreStackPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The real four-instruction atom/retained-cell path keeps SP at its input
before the final RET. RET adds two to the word SP; an endpoint ceiling
crossing additionally needs the caller no-wrap bound. -/
theorem gc_stop_stack_prefix {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) : CoreStackPrefix (st.regs .sp).toNat 4 st (gcStop4 st) := by
  have taken := gcStop2_taken old
  have ip1 : (gcStop1 st).ip = 306 := by change st.ip + 2 = 306; rw [entry]; rfl
  have ip2 : (gcStop2 st).ip = 249 := by
    rw [taken]
    change (gcStop1 st).ip + 2 + signedByte 0xc5 = 249
    rw [ip1]
    rfl
  have ip3 : (gcStop3 st).ip = 250 := by
    change (gcStop2 st).ip + 1 = 250
    rw [ip2]
    rfl
  have l1 : RuntimeCodeLoaded (gcStop1 st) := loaded
  have l2 : RuntimeCodeLoaded (gcStop2 st) := by
    rw [taken]
    exact runtimeCode_setIp l1 _
  have l3 : RuntimeCodeLoaded (gcStop3 st) := by
    simpa only [RuntimeCodeLoaded, gcStop3, execute, setReg, setIp] using l2
  have s0 := step_runtime_loaded loaded 304 entry (by decide) gc_window_cmp
  have s1 := step_runtime_loaded l1 306 ip1 (by decide) gc_window_jb
  have s2 := step_runtime_loaded l2 249 ip2 (by decide) cons_window_4
  have s3 := step_runtime_loaded l3 250 ip3 (by decide) cons_window_5
  have sp1 : (gcStop1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcStop2 st).regs .sp=st.regs .sp := by rw [taken]; rfl
  have sp3 : (gcStop3 st).regs .sp=st.regs .sp := by
    change (gcStop2 st).regs .sp=st.regs .sp
    exact sp2
  exact .succ (Nat.le_refl _) s0
    (.succ (by change ((gcStop1 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp1]; exact Nat.le_refl _) s1 (.succ (by change ((gcStop2 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp2]; exact Nat.le_refl _) s2 (.succ (by change ((gcStop3 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp3]; exact Nat.le_refl _) s3 (.zero _))))


/-- The real five-instruction car-call prefix bounds every instruction input
by the parent SP. The actual PUSH/CALL resources exclude decrement wrapping;
heap/code/car pointer and exact child SP posts are the original contracts. -/
theorem gc_enter_stack_prefix {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a = some (p,q)) (inSource : a < base) (newCell : mark ≤ a)
    (root : st.regs .di = encodeCell a) (dx : st.regs .dx = encodeCell mark) :
    CoreStackPrefix (st.regs .sp).toNat 5 st (gcEnter5 st) ∧ StagedHeap (gcEnter5 st) h mark base next ∧
    RuntimeCodeLoaded (gcEnter5 st) ∧ (gcEnter5 st).ip = 304 ∧
    (gcEnter5 st).regs .di = encodePtr p ∧
    (gcEnter5 st).regs .sp = st.regs .sp - 4 := by
  have baseBound : base < 8192 := by have := heap.lower; have := heap.capacity; omega
  have test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root, dx]
    intro lt
    have old := (gc_unsigned_test baseBound heap.order (p := .cell a) inSource).1 lt
    change a < mark at old
    omega
  have regs2 := gc_enter2_regs test
  have seg2 := gc_enter2_segments test
  have ip1 : (gcEnter1 st).ip = 306 := by change st.ip + 2 = 306; rw [entry]; rfl
  have ip2 : (gcEnter2 st).ip = 308 := by
    rw [gcEnter2_not_taken test]
    change (gcEnter1 st).ip + 2 = 308; rw [ip1]; rfl
  have ip3 : (gcEnter3 st).ip = 310 := by
    change (gcEnter2 st).ip + 2 = 310; rw [ip2]; rfl
  have ip4 : (gcEnter4 st).ip = 312 := by
    change (gcEnter3 st).ip + 2 = 312; rw [ip3]; rfl
  have ip5 : (gcEnter5 st).ip = 304 := by
    change (gcEnter4 st).ip + 3 + BitVec.ofNat 16 0xfff5 = 304
    rw [ip4]; rfl
  have code1 : RuntimeCodeLoaded (gcEnter1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcEnter2 st) := by
    rw [gcEnter2_not_taken test]
    exact runtimeCode_setIp code1 _
  have stage2 : StagedHeap (gcEnter2 st) h mark base next :=
    stagedHeap_frame heap (congrFun seg2 .ds) (gc_enter2_memory test) (congrFun regs2 .cx)
  have stack2 : StackWordLayout (gcEnter2 st) ((gcEnter2 st).regs .sp - 2) := by
    apply stack_decrement_layout (d := 2)
    · rw [seg2]; exact resources.cs
    · rw [seg2]; exact resources.ss
    · rw [regs2]; have := resources.lower; omega
    · rw [regs2]; exact resources.upper
  have stage3 : StagedHeap (gcEnter3 st) h mark base next := push_stagedHeap stage2 stack2 (.memory ⟨some .bx, some .di, 0, .ds⟩) 2
  have code3 : RuntimeCodeLoaded (gcEnter3 st) := push_runtime_loaded code2 stack2 (.memory ⟨some .bx, some .di, 0, .ds⟩) 2
  have regs3 : (gcEnter3 st).regs .di = encodeCell a := by
    change (gcEnter2 st).regs .di = encodeCell a
    rw [regs2]; exact root
  have fields3 : MachineCell (gcEnter3 st) (encodeCell a) (encodePtr p) (encodePtr q) := by
    simpa only [if_pos inSource] using stage3.encoded a p q source
  have car4 : (gcEnter4 st).regs .di = encodePtr p := by
    change loadWord (gcEnter3 st) .ds ((gcEnter3 st).regs .di + 0 + 0) = encodePtr p
    simpa [regs3] using fields3.1
  have stage4 : StagedHeap (gcEnter4 st) h mark base next :=
    stagedHeap_frame stage3 rfl rfl rfl
  have code4 : RuntimeCodeLoaded (gcEnter4 st) := runtimeCode_setReg (runtimeCode_setIp code3 _) _ _
  have sp4 : (gcEnter4 st).regs .sp = st.regs .sp - 2 := by
    change (gcEnter2 st).regs .sp - 2 = st.regs .sp - 2
    rw [regs2]
  have spNat : (st.regs .sp - 2).toNat = (st.regs .sp).toNat - 2 := by
    simpa using word_decrement_toNat (st.regs .sp) 2 (by have := resources.lower; omega)
  have stack4 : StackWordLayout (gcEnter4 st) ((gcEnter4 st).regs .sp - 2) := by
    apply stack_decrement_layout (d := 2)
    · change (gcEnter2 st).segments .cs = 0x7c0
      rw [seg2]; exact resources.cs
    · change (gcEnter2 st).segments .ss = 0x7c0
      rw [seg2]; exact resources.ss
    · rw [sp4, spNat]
      have := resources.lower; omega
    · rw [sp4, spNat]
      have := resources.upper; omega
  have stage5 := call_stagedHeap stage4 stack4 (BitVec.ofNat 16 0xfff5) 3
  have code5 := call_runtime_loaded code4 stack4 (BitVec.ofNat 16 0xfff5) 3
  refine ⟨?_, stage5, code5, ip5, ?_, ?_⟩
  · have sp1 : (gcEnter1 st).regs .sp=st.regs .sp := rfl
    have sp2 : (gcEnter2 st).regs .sp=st.regs .sp := congrFun regs2 .sp
    have sp3 : (gcEnter3 st).regs .sp=st.regs .sp-2 := by
      change (gcEnter2 st).regs .sp-2=st.regs .sp-2
      rw [sp2]
    exact .succ (Nat.le_refl _) (step_runtime_loaded loaded 304 entry (by decide) gc_window_cmp)
      (.succ (by change ((gcEnter1 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp1]; exact Nat.le_refl _) (step_runtime_loaded code1 306 ip1 (by decide) gc_window_jb)
        (.succ (by change ((gcEnter2 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp2]; exact Nat.le_refl _) (step_runtime_loaded code2 308 ip2 (by decide) gc_window_push_cdr)
          (.succ (by change ((gcEnter3 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp3,spNat]; omega) (step_runtime_loaded code3 310 ip3 (by decide) gc_window_car)
            (.succ (by change ((gcEnter4 st).regs .sp).toNat ≤ (st.regs .sp).toNat; rw [sp4,spNat]; omega) (step_runtime_loaded code4 312 ip4 (by decide) gc_window_call_car)
              (.zero _)))))
  · exact car4
  · change (gcEnter4 st).regs .sp - 2 = st.regs .sp - 4
    rw [sp4]
    apply BitVec.eq_of_toNat_eq
    have bound : (st.regs .sp).toNat < 65536 := (st.regs .sp).isLt
    have lower := resources.lower
    simp [BitVec.toNat_sub]
    omega


end SectorLisp.X86

#print axioms SectorLisp.X86.gc_stop_stack_prefix
#print axioms SectorLisp.X86.gc_enter_stack_prefix
