import SectorLisp.X86.HeapRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Actual CMP/JB/RetDi/RET actions on the GC stopping path. -/
def gcStop1 (st : State) := execute (.alu .cmp (.reg .di) (.reg .dx)) 2 st
def gcStop2 (st : State) := execute (.branch .below (signedByte 0xc5)) 2 (gcStop1 st)
def gcStop3 (st : State) := execute (.xchgReg .ax .di) 1 (gcStop2 st)
def gcStop4 (st : State) := execute .ret 1 (gcStop3 st)

theorem gc_window_cmp : decode ((List.range 6).map (fun i => binaryByte (304 + i))) =
    some (.alu .cmp (.reg .di) (.reg .dx), 2) := by decide

theorem gc_window_jb : decode ((List.range 6).map (fun i => binaryByte (306 + i))) =
    some (.branch .below (signedByte 0xc5), 2) := by decide

theorem gcStop2_taken {st : State} (old : (st.regs .di).toNat < (st.regs .dx).toNat) :
    gcStop2 st = setIp (gcStop1 st) ((gcStop1 st).ip + 2 + signedByte 0xc5) := by
  have carry : (gcStop1 st).flags.carry = true := (cmp_carry _ _ _).2 old
  unfold gcStop2
  simp only [execute, conditionHolds, carry]
  rfl

/-- Every step fetches its opcode from the fixed loaded binary. CMP/JB preserve
code bytes, so the branch target's original XCHG/RET can be fetched afterward. -/
theorem gc_stop_steps {st : State} (loaded : CodeLoaded st) (entry : st.ip = 304)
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
  have l1 : CodeLoaded (gcStop1 st) := loaded
  have l2 : CodeLoaded (gcStop2 st) := by
    rw [taken]
    exact codeLoaded_setIp l1 _
  have l3 : CodeLoaded (gcStop3 st) := by
    simpa only [CodeLoaded, gcStop3, execute, setReg, setIp] using l2
  have s0 := step_loaded loaded 304 entry (by decide) gc_window_cmp
  have s1 := step_loaded l1 306 ip1 (by decide) gc_window_jb
  have s2 := step_loaded l2 249 ip2 (by decide) cons_window_4
  have s3 := step_loaded l3 250 ip3 (by decide) cons_window_5
  exact .succ s0 (.succ s1 (.succ s2 (.succ s3 (.zero _))))

theorem gc_stop_registers {st : State}
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) (r : Reg) :
    (gcStop4 st).regs r = match r with
      | .ax => st.regs .di
      | .di => st.regs .ax
      | .sp => st.regs .sp + 2
      | _ => st.regs r := by
  unfold gcStop4 gcStop3
  rw [gcStop2_taken old]
  cases r <;> simp [execute, gcStop1, setReg, setIp, setFlags, readOperand]

theorem gc_stop_memory {st : State}
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) : (gcStop4 st).memory = st.memory := by
  unfold gcStop4 gcStop3
  rw [gcStop2_taken old]
  simp [execute, gcStop1, setFlags, setReg, setIp]

theorem gc_stop_segments {st : State}
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) : (gcStop4 st).segments = st.segments := by
  unfold gcStop4 gcStop3
  rw [gcStop2_taken old]
  simp [execute, gcStop1, setFlags, setReg, setIp]

theorem gc_stop_return {st : State}
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) :
    (gcStop4 st).ip = loadWord st .ss (st.regs .sp) := by
  unfold gcStop4 gcStop3
  rw [gcStop2_taken old]
  rfl

theorem gc_stop_heap {st : State} {h : Heap} {next : Nat} (heap : MachineHeap st h next)
    (old : (st.regs .di).toNat < (st.regs .dx).toNat) : MachineHeap (gcStop4 st) h next := by
  refine ⟨?_, heap.capacity, ?_, heap.domain, heap.children, ?_⟩
  · rw [gc_stop_segments old]
    exact heap.ds
  · rw [gc_stop_registers old .cx]
    exact heap.frontier
  · intro a p q hc
    have fields := heap.encoded a p q hc
    change read16 (gcStop4 st).memory (physical ((gcStop4 st).segments .ds) (encodeCell a)) = encodePtr p ∧
      read16 (gcStop4 st).memory (physical ((gcStop4 st).segments .ds) (encodeCell a + 2)) = encodePtr q
    rw [gc_stop_memory old, gc_stop_segments old]
    exact fields

/-- The return word is within the boot stack segment and below the heap. -/
structure GcStopResources (st : State) : Prop where
  cs : st.segments .cs = 0x7c0
  ss : st.segments .ss = 0x7c0
  stackLower : 512 ≤ (st.regs .sp).toNat
  stackUpper : (st.regs .sp).toNat + 1 < 32768

theorem gc_stop_return_word_bounds {st : State} (resources : GcStopResources st) :
    (st.regs .sp).toNat + 1 < 65536 ∧
    (physical (st.segments .ss) (st.regs .sp)).toNat + 1 < 1048576 := by
  have bound := resources.stackUpper
  constructor
  · omega
  · rw [resources.ss, physical_boot_toNat]
    omega

/-- Atom/old-cell classification derives the branch condition from the Lisp
representation. It does not assume which instructions the machine will take. -/
theorem gc_old_refines_lisp {st : State} {h : Heap} {next mark : Nat}
    (heap : MachineHeap st h next) (loaded : CodeLoaded st) (entry : st.ip = 304)
    (resources : GcStopResources st) (order : mark ≤ next) {p : Ptr} (hp : PtrInHeap next p)
    (root : st.regs .di = encodePtr p) (markReg : st.regs .dx = encodeCell mark)
    (old : OldPtr mark p) :
    Steps 4 st (gcStop4 st) ∧ MachineHeap (gcStop4 st) h next ∧
    (gcStop4 st).regs .ax = encodePtr p ∧ (gcStop4 st).regs .cx = st.regs .cx ∧
    (gcStop4 st).memory = st.memory ∧ (gcStop4 st).ip = loadWord st .ss (st.regs .sp) ∧
    (st.regs .sp).toNat + 1 < 65536 ∧
    (physical (st.segments .ss) (st.regs .sp)).toNat + 1 < 1048576 := by
  have test : (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root, markReg]
    exact (gc_unsigned_test heap.capacity order hp).2 old
  exact ⟨gc_stop_steps loaded entry test, gc_stop_heap heap test,
    (gc_stop_registers test .ax).trans root, gc_stop_registers test .cx,
    gc_stop_memory test, gc_stop_return test, gc_stop_return_word_bounds resources⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_window_cmp
#print axioms SectorLisp.X86.gc_window_jb
#print axioms SectorLisp.X86.gcStop2_taken
#print axioms SectorLisp.X86.gc_stop_steps
#print axioms SectorLisp.X86.gc_stop_registers
#print axioms SectorLisp.X86.gc_stop_memory
#print axioms SectorLisp.X86.gc_stop_segments
#print axioms SectorLisp.X86.gc_stop_return
#print axioms SectorLisp.X86.gc_stop_heap
#print axioms SectorLisp.X86.gc_old_refines_lisp

#print axioms SectorLisp.X86.gc_stop_return_word_bounds
