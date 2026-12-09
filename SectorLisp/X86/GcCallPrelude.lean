import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.GcFootprint

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def gcCall1 (st : State) := execute (.pop .dx) 1 st
def gcCall2 (st : State) := execute (.mov (.reg .si) (.reg .cx)) 2 (gcCall1 st)
def gcCall3 (st : State) := execute (.xchgReg .ax .di) 1 (gcCall2 st)
def gcCall4 (st : State) := execute (.callRelative (BitVec.ofNat 16 0xff69)) 3 (gcCall3 st)

private theorem word_add_sub_cancel (x y : Word) : x+y-y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

macro "gc_call_simp" : tactic => `(tactic| simp [gcCall1, gcCall2, gcCall3, gcCall4,
  execute, readOperand, writeOperand, setReg, setIp, storeWord, setMemory, word_add_sub_cancel])

/-- The four real actions recover the saved mark and prepare the root and
scratch base without assuming a GC calling convention in the initial state. -/
theorem gc_call_regs (st : State) (reg : Reg) : (gcCall4 st).regs reg =
    match reg with
    | .dx => loadWord st .ss (st.regs .sp)
    | .si => st.regs .cx
    | .di => st.regs .ax
    | .ax => st.regs .di
    | _ => st.regs reg := by
  cases reg <;> gc_call_simp

theorem gc_call_segments (st : State) : (gcCall4 st).segments = st.segments := rfl

theorem gc_call_direction (st : State) : (gcCall4 st).flags.direction = st.flags.direction := rfl

/-- CALL overwrites the consumed saved-mark slot with the exact return address
455. This comes from the real instruction length and actual stack actions. -/
theorem gc_call_memory (st : State) (entry : st.ip = 448) :
    (gcCall4 st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp)) 455 := by
  gc_call_simp
  rw [entry]
  rfl

/-- The fixed bytes at 448,449,451,452 are fetched and executed individually.
The CALL store preserves code and heap by the explicit bounded stack layout. -/
theorem gc_call_runtime {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 448) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    Steps 4 st (gcCall4 st) ∧ StagedHeap (gcCall4 st) h mark base next ∧
    RuntimeCodeLoaded (gcCall4 st) ∧ (gcCall4 st).ip = 304 := by
  have ip1 : (gcCall1 st).ip = 449 := by
    change st.ip+1=449; rw [entry]; rfl
  have ip2 : (gcCall2 st).ip = 451 := by
    change (gcCall1 st).ip+2=451; rw [ip1]; rfl
  have ip3 : (gcCall3 st).ip = 452 := by
    change (gcCall2 st).ip+1=452; rw [ip2]; rfl
  have ip4 : (gcCall4 st).ip = 304 := by
    change (gcCall3 st).ip+3+BitVec.ofNat 16 0xff69=304
    rw [ip3]; rfl
  have stage1 : StagedHeap (gcCall1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have stage2 : StagedHeap (gcCall2 st) h mark base next := stagedHeap_frame stage1 rfl rfl rfl
  have stage3 : StagedHeap (gcCall3 st) h mark base next := stagedHeap_frame stage2 rfl rfl rfl
  have code1 : RuntimeCodeLoaded (gcCall1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcCall2 st) := loaded
  have code3 : RuntimeCodeLoaded (gcCall3 st) := loaded
  have callSp : (gcCall3 st).regs .sp-2=st.regs .sp := by gc_call_simp
  have layout : StackWordLayout (gcCall3 st) ((gcCall3 st).regs .sp-2) := by
    rw [callSp]
    exact ⟨cs,ss,lower,by omega⟩
  have stage4 := call_stagedHeap stage3 layout (BitVec.ofNat 16 0xff69) 3
  have code4 := call_runtime_loaded code3 layout (BitVec.ofNat 16 0xff69) 3
  exact ⟨.succ (step_runtime_loaded loaded 448 entry (by decide) (by decide))
    (.succ (step_runtime_loaded code1 449 ip1 (by decide) (by decide))
      (.succ (step_runtime_loaded code2 451 ip2 (by decide) (by decide))
        (.succ (step_runtime_loaded code3 452 ip3 (by decide) (by decide)) (.zero _)))),
    stage4,code4,ip4⟩

/-- The actual CALL's input return word is 455, as needed by recursive RET. -/
theorem gc_call_return_word {st : State} (entry : st.ip = 448) :
    loadWord (gcCall4 st) .ss ((gcCall4 st).regs .sp) = 455 := by
  rw [gc_call_regs]
  change read16 (gcCall4 st).memory (physical ((gcCall4 st).segments .ss) (st.regs .sp)) = 455
  rw [gc_call_segments, gc_call_memory st entry]
  exact write16_at _ _ _

/-- CALL's two actual byte stores preserve every caller word above the saved
mark. This includes the saved environment and the evaluator's return word. -/
theorem gc_call_caller_word {st : State} (entry : st.ip = 448)
    (ss : st.segments .ss = 0x7c0) (stackUpper : (st.regs .sp).toNat+1 < 32768)
    {offset : Word} (above : (st.regs .sp).toNat+2 ≤ offset.toNat)
    (upper : offset.toNat+1 < 32768) :
    loadWord (gcCall4 st) .ss offset = loadWord st .ss offset := by
  let stored := physical (st.segments .ss) (st.regs .sp)
  let p := physical (st.segments .ss) offset
  have storeNat : stored.toNat = 31744+(st.regs .sp).toNat := by
    change (physical (st.segments .ss) (st.regs .sp)).toNat = _
    rw [ss,physical_boot_toNat]
  have point : p.toNat = 31744+offset.toNat := by
    change (physical (st.segments .ss) offset).toNat = _
    rw [ss,physical_boot_toNat]
  have next : (p+1).toNat = p.toNat+1 := address_next_toNat (by omega)
  change read16 (gcCall4 st).memory (physical ((gcCall4 st).segments .ss) offset) = read16 st.memory p
  rw [gc_call_segments, gc_call_memory st entry]
  change read16 (write16 st.memory stored 455) p = read16 st.memory p
  unfold read16
  rw [write16_interval_frame (address := stored) (p := p)
    (lower := stored.toNat) (upper := stored.toNat+2)
    (by omega) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega)),
    write16_interval_frame (address := stored) (p := p+1)
    (lower := stored.toNat) (upper := stored.toNat+2)
    (by omega) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega))]

/-- The actual prelude's only memory write is its two-byte CALL return slot.
This protects both lower symbol bytes and upper caller bytes. -/
theorem gc_call_byte_frame {st : State} (entry : st.ip = 448)
    (ss : st.segments .ss = 0x7c0) (upper : (st.regs .sp).toNat+1 < 32768)
    {p : Address} (outside : p.toNat < 31744+(st.regs .sp).toNat ∨
      31744+(st.regs .sp).toNat+2 ≤ p.toNat) :
    (gcCall4 st).memory p = st.memory p := by
  have point : (physical (st.segments .ss) (st.regs .sp)).toNat = 31744+(st.regs .sp).toNat := by
    rw [ss,physical_boot_toNat]
  rw [gc_call_memory st entry]
  exact write16_interval_frame
    (lower := 31744+(st.regs .sp).toNat) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_call_regs
#print axioms SectorLisp.X86.gc_call_segments
#print axioms SectorLisp.X86.gc_call_direction
#print axioms SectorLisp.X86.gc_call_memory
#print axioms SectorLisp.X86.gc_call_runtime
#print axioms SectorLisp.X86.gc_call_return_word
#print axioms SectorLisp.X86.gc_call_caller_word

#print axioms SectorLisp.X86.gc_call_byte_frame
