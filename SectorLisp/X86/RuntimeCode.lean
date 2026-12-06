import SectorLisp.X86.LoadedCode

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The fixed interpreter bytes before its first writable symbol-table entry.
Intern can legitimately change offsets 471 and above, including image padding. -/
def RuntimeCodeLoaded (st : State) : Prop := ∀ i : Nat, i < 471 →
  (st.memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i

theorem runtimeCode_of_image {st : State} (loaded : CodeLoaded st) :
    RuntimeCodeLoaded st := fun i hi => loaded i (by omega)

theorem runtimeCode_setReg {st : State} (loaded : RuntimeCodeLoaded st)
    (r : Reg) (v : Word) : RuntimeCodeLoaded (setReg st r v) := loaded

theorem runtimeCode_setIp {st : State} (loaded : RuntimeCodeLoaded st)
    (ip : Word) : RuntimeCodeLoaded (setIp st ip) := loaded

/-- Byte writes into the bounded symbol region preserve executable bytes.
Disjointness is derived from offsets and boot segments, not assumed as a frame. -/
theorem runtimeCode_symbol_store {st : State} (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0)
    (offset : Word) (lower : 471 ≤ offset.toNat) (upper : offset.toNat < 32768)
    (value : Byte) :
    RuntimeCodeLoaded (setMemory st
      (storeByte st.memory (physical (st.segments .ds) offset) value)) := by
  intro i hi
  have code : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat = 31744 + i := by
    rw [cs, physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have target : (physical (st.segments .ds) offset).toNat = 31744 + offset.toNat := by
    rw [ds, physical_boot_toNat]
  have separate : physical (st.segments .cs) (BitVec.ofNat 16 i) ≠
      physical (st.segments .ds) offset := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [code, target] at this
    omega
  change ((storeByte st.memory (physical (st.segments .ds) offset) value)
    (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
  rw [storeByte, if_neg separate]
  exact loaded i hi

private theorem take_range_six (count : Nat) (bound : count ≤ 6) :
    (List.range 6).take count = List.range count := by
  have alternatives : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨
      count = 4 ∨ count = 5 ∨ count = 6 := by omega
  rcases alternatives with h | h | h | h | h | h | h <;> subst count <;> rfl

/-- Only the consumed prefix must be fixed; the remaining fetch lookups may
refer to writable data and are not additional architectural memory events. -/
theorem fetch_runtime_prefix {st : State} (loaded : RuntimeCodeLoaded st)
    (offset count : Nat) (ip : st.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (codeBound : offset + count ≤ 471) :
    (fetch st).take count = (List.range count).map (fun i => binaryByte (offset + i)) := by
  unfold fetch
  rw [← List.map_take, take_range_six count countBound]
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  have address : st.ip + BitVec.ofNat 16 i = BitVec.ofNat 16 (offset + i) := by
    rw [ip]
    exact BitVec.ofNat_add_ofNat offset i
  rw [address]
  exact loaded (offset + i) (by omega)

/-- A decoder certificate over all suffixes establishes that a fixed prefix
suffices, without requiring writable look-ahead bytes to equal the image. -/
theorem step_runtime_window {st : State} (loaded : RuntimeCodeLoaded st)
    (offset count : Nat) (ip : st.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (codeBound : offset + count ≤ 471)
    {instruction : Instruction} {length : Nat}
    (decoded : ∀ suffix : List Nat,
      decode ((List.range count).map (fun i => binaryByte (offset + i)) ++ suffix) =
        some (instruction, length)) :
    step st = some (execute instruction length st) := by
  have consumed :=  fetch_runtime_prefix loaded offset count ip countBound codeBound
  have window := decoded ((fetch st).drop count)
  rw [← consumed, List.take_append_drop] at window
  unfold step
  rw [window]
  rfl

/-- This exact fixed-byte certificate ignores all bytes after the RET opcode. -/
theorem runtime_final_ret_decode (suffix : List Nat) :
    decode ((List.range 1).map (fun i => binaryByte (468 + i)) ++ suffix) =
      some (.ret, 1) := by
  rfl

/-- Eval's actual final RET can be fetched even after Intern has changed bytes
471 and above, which occur in the mathematical six-byte fetch window. -/
theorem runtime_final_ret_step {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 468) : step st = some (execute .ret 1 st) := by
  exact step_runtime_window loaded 468 1 entry (by decide) (by decide) runtime_final_ret_decode

theorem runtime_final_ret_machine {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 468) :
    Steps 1 st (execute .ret 1 st) ∧
    (execute .ret 1 st).ip = loadWord st .ss (st.regs .sp) ∧
    RuntimeCodeLoaded (execute .ret 1 st) :=
  ⟨.succ (runtime_final_ret_step loaded entry) (.zero _), rfl, loaded⟩

/-- The writable boundary is certified from the pinned image. Establishing the
complete Intern scan/write behavior remains a separate machine proof. -/
theorem runtime_symbol_boundary : binaryByte 470 = 0 ∧ binaryByte 471 = 0 := by decide

end SectorLisp.X86

#print axioms SectorLisp.X86.runtimeCode_of_image
#print axioms SectorLisp.X86.runtimeCode_symbol_store
#print axioms SectorLisp.X86.fetch_runtime_prefix
#print axioms SectorLisp.X86.step_runtime_window
#print axioms SectorLisp.X86.runtime_final_ret_decode
#print axioms SectorLisp.X86.runtime_final_ret_step
#print axioms SectorLisp.X86.runtime_final_ret_machine
#print axioms SectorLisp.X86.runtime_symbol_boundary
