import SectorLisp.X86.GcStack

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The actual first recursive-call prefix: CMP/JB, save cdr, read car, CALL Gc. -/
def gcEnter1 (st : State) := gcStop1 st
def gcEnter2 (st : State) := gcStop2 st
def gcEnter3 (st : State) := execute (.push (.memory ⟨some .bx, some .di, 0, .ds⟩)) 2 (gcEnter2 st)
def gcEnter4 (st : State) := execute (.mov (.reg .di) (.memory ⟨some .di, none, 0, .ds⟩)) 2 (gcEnter3 st)
def gcEnter5 (st : State) := execute (.callRelative (BitVec.ofNat 16 0xfff5)) 3 (gcEnter4 st)

theorem gcEnter2_not_taken {st : State}
    (newCell : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    gcEnter2 st = setIp (gcEnter1 st) ((gcEnter1 st).ip + 2) := by
  have carry : (gcStop1 st).flags.carry = false := by
    cases flag : (gcStop1 st).flags.carry with
    | false => rfl
    | true => exact False.elim (newCell ((cmp_carry _ _ _).1 flag))
  simp only [gcEnter2, gcStop2, execute, conditionHolds, carry]
  rfl

theorem gc_enter2_regs {st : State}
    (newCell : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    (gcEnter2 st).regs = st.regs := by
  rw [gcEnter2_not_taken newCell]
  rfl

theorem gc_enter2_memory {st : State}
    (newCell : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    (gcEnter2 st).memory = st.memory := by
  rw [gcEnter2_not_taken newCell]
  rfl

theorem gc_enter2_segments {st : State}
    (newCell : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    (gcEnter2 st).segments = st.segments := by
  rw [gcEnter2_not_taken newCell]
  rfl

structure GcFrameResources (st : State) : Prop where
  cs : st.segments .cs = 0x7c0
  ss : st.segments .ss = 0x7c0
  bx : st.regs .bx = 2
  lower : 516 ≤ (st.regs .sp).toNat
  upper : (st.regs .sp).toNat + 1 < 32768

theorem gc_window_push_cdr : decode ((List.range 6).map (fun i => binaryByte (308 + i))) =
    some (.push (.memory ⟨some .bx, some .di, 0, .ds⟩), 2) := by decide

theorem gc_window_car : decode ((List.range 6).map (fun i => binaryByte (310 + i))) =
    some (.mov (.reg .di) (.memory ⟨some .di, none, 0, .ds⟩), 2) := by decide

theorem gc_window_call_car : decode ((List.range 6).map (fun i => binaryByte (312 + i))) =
    some (.callRelative (BitVec.ofNat 16 0xfff5), 3) := by decide

/-- Resource bounds derive both real stack-store locations and the input state
of the recursive car call. No recursive-call postcondition is assumed here. -/
theorem gc_enter_car {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : CodeLoaded st) (entry : st.ip = 304)
    (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a = some (p,q)) (inSource : a < base) (newCell : mark ≤ a)
    (root : st.regs .di = encodeCell a) (dx : st.regs .dx = encodeCell mark) :
    Steps 5 st (gcEnter5 st) ∧ StagedHeap (gcEnter5 st) h mark base next ∧
    CodeLoaded (gcEnter5 st) ∧ (gcEnter5 st).ip = 304 ∧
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
  have code1 : CodeLoaded (gcEnter1 st) := loaded
  have code2 : CodeLoaded (gcEnter2 st) := by
    rw [gcEnter2_not_taken test]
    exact codeLoaded_setIp code1 _
  have stage2 : StagedHeap (gcEnter2 st) h mark base next :=
    stagedHeap_frame heap (congrFun seg2 .ds) (gc_enter2_memory test) (congrFun regs2 .cx)
  have stack2 : StackWordLayout (gcEnter2 st) ((gcEnter2 st).regs .sp - 2) := by
    apply stack_decrement_layout (d := 2)
    · rw [seg2]; exact resources.cs
    · rw [seg2]; exact resources.ss
    · rw [regs2]; have := resources.lower; omega
    · rw [regs2]; exact resources.upper
  have stage3 : StagedHeap (gcEnter3 st) h mark base next := push_stagedHeap stage2 stack2 (.memory ⟨some .bx, some .di, 0, .ds⟩) 2
  have code3 : CodeLoaded (gcEnter3 st) := push_loaded code2 stack2 (.memory ⟨some .bx, some .di, 0, .ds⟩) 2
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
  have code4 : CodeLoaded (gcEnter4 st) := codeLoaded_setReg (codeLoaded_setIp code3 _) _ _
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
  have code5 := call_loaded code4 stack4 (BitVec.ofNat 16 0xfff5) 3
  refine ⟨?_, stage5, code5, ip5, ?_, ?_⟩
  · exact .succ (step_loaded loaded 304 entry (by decide) gc_window_cmp)
      (.succ (step_loaded code1 306 ip1 (by decide) gc_window_jb)
        (.succ (step_loaded code2 308 ip2 (by decide) gc_window_push_cdr)
          (.succ (step_loaded code3 310 ip3 (by decide) gc_window_car)
            (.succ (step_loaded code4 312 ip4 (by decide) gc_window_call_car) (.zero _)))))
  · exact car4
  · change (gcEnter4 st).regs .sp - 2 = st.regs .sp - 4
    rw [sp4]
    apply BitVec.eq_of_toNat_eq
    have bound : (st.regs .sp).toNat < 65536 := (st.regs .sp).isLt
    have lower := resources.lower
    simp [BitVec.toNat_sub]
    omega

end SectorLisp.X86

#print axioms SectorLisp.X86.gcEnter2_not_taken
#print axioms SectorLisp.X86.gc_enter2_regs
#print axioms SectorLisp.X86.gc_enter2_memory
#print axioms SectorLisp.X86.gc_enter2_segments
#print axioms SectorLisp.X86.gc_window_push_cdr
#print axioms SectorLisp.X86.gc_window_car
#print axioms SectorLisp.X86.gc_window_call_car
#print axioms SectorLisp.X86.gc_enter_car
