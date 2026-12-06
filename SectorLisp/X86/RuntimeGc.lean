import SectorLisp.X86.RuntimeCode
import SectorLisp.X86.GcFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- All six mathematical fetch lookups of Cons/GC lie in the immutable runtime
prefix. The final Eval RET uses its separate one-byte certificate. -/
theorem fetch_runtime_six {st : State} (loaded : RuntimeCodeLoaded st)
    (offset : Nat) (ip : st.ip = BitVec.ofNat 16 offset) (bound : offset + 6 ≤ 471) :
    fetch st = (List.range 6).map (fun i => binaryByte (offset+i)) :=
  fetch_runtime_prefix loaded offset 6 ip (by decide) bound

theorem step_runtime_loaded {st : State} (loaded : RuntimeCodeLoaded st)
    (offset : Nat) (ip : st.ip = BitVec.ofNat 16 offset) (bound : offset + 6 ≤ 471)
    {instruction : Instruction} {length : Nat}
    (decoded : decode ((List.range 6).map (fun i => binaryByte (offset+i))) = some (instruction,length)) :
    step st = some (execute instruction length st) := by
  unfold step
  rw [fetch_runtime_six loaded offset ip bound, decoded]
  rfl

theorem runtimeCode_storeWord {st : State} (loaded : RuntimeCodeLoaded st)
    (segment : Segment) (offset value : Word)
    (apart : ∀ i : Nat, i < 471 →
      physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments segment) offset ∧
      physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments segment) offset + 1) :
    RuntimeCodeLoaded (storeWord st segment offset value) := by
  intro i hi
  change ((write16 st.memory (physical (st.segments segment) offset) value)
    (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
  rw [write16_frame (apart i hi).1 (apart i hi).2]
  exact loaded i hi

theorem runtimeCode_stack_store {st : State} (loaded : RuntimeCodeLoaded st)
    {offset : Word} (layout : StackWordLayout st offset) (value : Word) :
    RuntimeCodeLoaded (storeWord st .ss offset value) :=
  runtimeCode_storeWord loaded .ss offset value (fun i hi => stack_code_apart layout i (by omega))

theorem push_runtime_loaded {st : State} (loaded : RuntimeCodeLoaded st)
    (layout : StackWordLayout st (st.regs .sp - 2))
    (source : Operand) (length : Nat) :
    RuntimeCodeLoaded (execute (.push source) length st) := by
  let before := setReg (setIp st (st.ip + BitVec.ofNat 16 length)) .sp (st.regs .sp - 2)
  have code : RuntimeCodeLoaded before := runtimeCode_setReg (runtimeCode_setIp loaded _) _ _
  have space : StackWordLayout before (st.regs .sp - 2) :=
    ⟨layout.cs, layout.ss, layout.lower, layout.upper⟩
  exact runtimeCode_stack_store code space _

theorem call_runtime_loaded {st : State} (loaded : RuntimeCodeLoaded st)
    (layout : StackWordLayout st (st.regs .sp - 2))
    (displacement : Word) (length : Nat) :
    RuntimeCodeLoaded (execute (.callRelative displacement) length st) := by
  let before := setReg (setIp st (st.ip + BitVec.ofNat 16 length)) .sp (st.regs .sp - 2)
  have code : RuntimeCodeLoaded before := runtimeCode_setReg (runtimeCode_setIp loaded _) _ _
  have space : StackWordLayout before (st.regs .sp - 2) :=
    ⟨layout.cs, layout.ss, layout.lower, layout.upper⟩
  have saved := runtimeCode_stack_store code space (st.ip + BitVec.ofNat 16 length)
  exact runtimeCode_setIp saved _

theorem cons_runtime_loaded {st : State} (loaded : RuntimeCodeLoaded st) (space : ConsSpace st) :
    RuntimeCodeLoaded (cons1 st) ∧ RuntimeCodeLoaded (cons2 st) ∧ RuntimeCodeLoaded (cons3 st) ∧
      RuntimeCodeLoaded (cons4 st) ∧ RuntimeCodeLoaded (cons5 st) ∧ RuntimeCodeLoaded (cons6 st) := by
  have first : RuntimeCodeLoaded (cons1 st) := loaded
  have second : RuntimeCodeLoaded (cons2 st) := by
    intro i hi
    change ((cons2 st).memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
    rw [cons2_memory, write16_frame (space.codeFirst i (by omega)).1 (space.codeFirst i (by omega)).2]
    exact loaded i hi
  have third : RuntimeCodeLoaded (cons3 st) := by
    intro i hi
    change ((cons3 st).memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
    rw [cons3_memory, write16_frame (space.codeSecond i (by omega)).1 (space.codeSecond i (by omega)).2,
      write16_frame (space.codeFirst i (by omega)).1 (space.codeFirst i (by omega)).2]
    exact loaded i hi
  exact ⟨first, second, third, third, third, third⟩

/-- The actual loaded machine code takes six CPU steps, including RET. All
later instruction bytes follow from initial code separation and real stores. -/
theorem cons_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st) (ip : st.ip = 240)
    (space : ConsSpace st) : Steps 6 st (cons6 st) := by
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
  exact .succ s0 (.succ s1 (.succ s2 (.succ s3 (.succ s4 (.succ s5 (.zero _))))))

theorem gc_stop_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) : Steps 4 st (gcStop4 st) := by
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
  exact .succ s0 (.succ s1 (.succ s2 (.succ s3 (.zero _))))

theorem gc_adjust_runtime_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 324) :
    Steps 3 st (gcAdjust3 st) := by
  have ip1 : (gcAdjust1 st).ip = 326 := by
    change st.ip + 2 = 326; rw [entry]; rfl
  have ip2 : (gcAdjust2 st).ip = 328 := by
    change (gcAdjust1 st).ip + 2 = 328; rw [ip1]; rfl
  have l1 : RuntimeCodeLoaded (gcAdjust1 st) := loaded
  have l2 : RuntimeCodeLoaded (gcAdjust2 st) := l1
  exact .succ (step_runtime_loaded loaded 324 entry (by decide) gc_window_sub)
    (.succ (step_runtime_loaded l1 326 ip1 (by decide) gc_window_add)
      (.succ (step_runtime_loaded l2 328 ip2 (by decide) gc_window_ret) (.zero _)))

theorem gc_enter_runtime_car {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a = some (p,q)) (inSource : a < base) (newCell : mark ≤ a)
    (root : st.regs .di = encodeCell a) (dx : st.regs .dx = encodeCell mark) :
    Steps 5 st (gcEnter5 st) ∧ StagedHeap (gcEnter5 st) h mark base next ∧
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
  · exact .succ (step_runtime_loaded loaded 304 entry (by decide) gc_window_cmp)
      (.succ (step_runtime_loaded code1 306 ip1 (by decide) gc_window_jb)
        (.succ (step_runtime_loaded code2 308 ip2 (by decide) gc_window_push_cdr)
          (.succ (step_runtime_loaded code3 310 ip3 (by decide) gc_window_car)
            (.succ (step_runtime_loaded code4 312 ip4 (by decide) gc_window_call_car) (.zero _)))))
  · exact car4
  · change (gcEnter4 st).regs .sp - 2 = st.regs .sp - 4
    rw [sp4]
    apply BitVec.eq_of_toNat_eq
    have bound : (st.regs .sp).toNat < 65536 := (st.regs .sp).isLt
    have lower := resources.lower
    simp [BitVec.toNat_sub]
    omega


end SectorLisp.X86

#print axioms SectorLisp.X86.fetch_runtime_six
#print axioms SectorLisp.X86.step_runtime_loaded
#print axioms SectorLisp.X86.runtimeCode_storeWord
#print axioms SectorLisp.X86.runtimeCode_stack_store
#print axioms SectorLisp.X86.push_runtime_loaded
#print axioms SectorLisp.X86.call_runtime_loaded
#print axioms SectorLisp.X86.cons_runtime_loaded
#print axioms SectorLisp.X86.cons_runtime_steps
#print axioms SectorLisp.X86.gc_stop_runtime_steps
#print axioms SectorLisp.X86.gc_adjust_runtime_steps
#print axioms SectorLisp.X86.gc_enter_runtime_car
