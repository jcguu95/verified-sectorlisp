import SectorLisp.X86.Core
import SectorLisp.X86.Memory

namespace SectorLisp.X86

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def binaryByte (offset : Nat) : Nat := Binary.bytes[offset]?.getD 0

/-- Actual fixed bytes are loaded at CS offsets; IP and registers are free. -/
def CodeLoaded (st : State) : Prop := ∀ i : Nat, i < 512 →
  (st.memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i

theorem codeLoaded_setReg {st : State} (loaded : CodeLoaded st) (r : Reg) (v : Word) :
    CodeLoaded (setReg st r v) := loaded

theorem codeLoaded_setIp {st : State} (loaded : CodeLoaded st) (ip : Word) :
    CodeLoaded (setIp st ip) := loaded

/-- Protecting the input code interval derives loaded-code preservation after a
word store; it is not assumed separately for each later instruction. -/
theorem codeLoaded_storeWord {st : State} (loaded : CodeLoaded st)
    (segment : Segment) (offset value : Word)
    (disjoint : ∀ i : Nat, i < 512 →
      physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments segment) offset ∧
      physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments segment) offset + 1) :
    CodeLoaded (storeWord st segment offset value) := by
  intro i hi
  change ((write16 st.memory (physical (st.segments segment) offset) value)
    (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
  rw [write16_frame (disjoint i hi).1 (disjoint i hi).2]
  exact loaded i hi

/-- Decode from actual CS:IP memory after relating each byte to the fixed image. -/
theorem fetch_loaded {st : State} (loaded : CodeLoaded st) (offset : Nat)
    (ip : st.ip = BitVec.ofNat 16 offset) (bound : offset + 6 ≤ 512) :
    fetch st = (List.range 6).map (fun i => binaryByte (offset + i)) := by
  unfold fetch
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  have address : st.ip + BitVec.ofNat 16 i = BitVec.ofNat 16 (offset + i) := by
    rw [ip]
    exact BitVec.ofNat_add_ofNat offset i
  rw [address]
  exact loaded (offset + i) (by omega)

theorem step_loaded {st : State} (loaded : CodeLoaded st) (offset : Nat)
    (ip : st.ip = BitVec.ofNat 16 offset) (bound : offset + 6 ≤ 512)
    {instruction : Instruction} {length : Nat}
    (decoded : decode ((List.range 6).map (fun i => binaryByte (offset + i))) = some (instruction, length)) :
    step st = some (execute instruction length st) := by
  unfold step
  rw [fetch_loaded loaded offset ip bound, decoded]
  rfl

theorem step_flags {st next : State} (stepped : step st = some next) : next.flags = st.flags := by
  cases decoded : decode (fetch st) with
  | none => simp [step, decoded] at stepped
  | some pair =>
    rcases pair with ⟨instruction, length⟩
    simp [step, decoded] at stepped
    subst next
    exact execute_flags instruction length st

theorem steps_flags {n : Nat} {st final : State} (run : Steps n st final) : final.flags = st.flags := by
  induction run with
  | zero st => rfl
  | succ stepped remaining ih => exact ih.trans (step_flags stepped)

theorem steps_trans {n m : Nat} {st middle final : State}
    (first : Steps n st middle) (second : Steps m middle final) : Steps (n + m) st final := by
  induction first with
  | zero => simpa using second
  | succ stepped remaining ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Steps.succ stepped (ih second)

/-- Each consumed instruction window is checked against the actual fixed bytes. -/
theorem cons_window_0 : decode ((List.range 6).map (fun i => binaryByte (240 + i))) =
    some (.xchgReg .di .cx, 2) := by decide

theorem cons_window_1 : decode ((List.range 6).map (fun i => binaryByte (242 + i))) =
    some (.mov (.memory ⟨some .di, none, 0, .ds⟩) (.reg .cx), 2) := by decide

theorem cons_window_2 : decode ((List.range 6).map (fun i => binaryByte (244 + i))) =
    some (.mov (.memory ⟨some .bx, some .di, 0, .ds⟩) (.reg .ax), 2) := by decide

theorem cons_window_3 : decode ((List.range 6).map (fun i => binaryByte (246 + i))) =
    some (.lea .cx ⟨some .di, none, 4, .ds⟩, 3) := by decide

theorem cons_window_4 : decode ((List.range 6).map (fun i => binaryByte (249 + i))) =
    some (.xchgReg .ax .di, 1) := by decide

theorem cons_window_5 : decode ((List.range 6).map (fun i => binaryByte (250 + i))) =
    some (.ret, 1) := by decide

end SectorLisp.X86

#print axioms SectorLisp.X86.codeLoaded_storeWord
#print axioms SectorLisp.X86.fetch_loaded
#print axioms SectorLisp.X86.step_loaded
#print axioms SectorLisp.X86.step_flags
#print axioms SectorLisp.X86.steps_flags
#print axioms SectorLisp.X86.steps_trans
#print axioms SectorLisp.X86.cons_window_0
#print axioms SectorLisp.X86.cons_window_1
#print axioms SectorLisp.X86.cons_window_2
#print axioms SectorLisp.X86.cons_window_3
#print axioms SectorLisp.X86.cons_window_4
#print axioms SectorLisp.X86.cons_window_5
