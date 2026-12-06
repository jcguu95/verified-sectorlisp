import SectorLisp.X86.Memory

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Sequential byte stores on the same 20-bit RAM as the CPU model.
The MOVSB/REP instruction action will reuse this helper; no Lisp GC operation
or correctness postcondition is part of its definition. -/
def forwardCopyBytes : Nat → Memory → Address → Address → Memory
  | 0, memory, _, _ => memory
  | n + 1, memory, destination, source =>
      forwardCopyBytes n (storeByte memory destination (memory source))
        (destination + 1) (source + 1)

private theorem address_one : (1 : Address) = BitVec.ofNat 20 1 := by decide
private theorem address_zero : BitVec.ofNat 20 0 = (0 : Address) := by decide
private theorem word_one : (1 : Word) = BitVec.ofNat 16 1 := by decide
private theorem word_zero : BitVec.ofNat 16 0 = (0 : Word) := by decide

private theorem byte_offset_succ (base : Address) (i : Nat) :
    base + BitVec.ofNat 20 (i + 1) = (base + 1) + BitVec.ofNat 20 i := by
  have offset : BitVec.ofNat 20 (i + 1) = BitVec.ofNat 20 1 + BitVec.ofNat 20 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset, address_one, BitVec.add_assoc]

private theorem byte_offset_next (base : Address) (i : Nat) :
    (base + BitVec.ofNat 20 i) + 1 = base + BitVec.ofNat 20 (i + 1) := by
  change (base + BitVec.ofNat 20 i) + BitVec.ofNat 20 1 = _
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem byte_offset_toNat (base : Address) (i : Nat)
    (bound : base.toNat + i < 1048576) :
    (base + BitVec.ofNat 20 i).toNat = base.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Byte writes do not change any address outside the actual destination list.
This frame does not assume disjoint source and destination regions. -/
theorem forwardCopyBytes_frame (count : Nat) (memory : Memory) (destination source : Address)
    {p : Address} (apart : ∀ i, i < count → p ≠ destination + BitVec.ofNat 20 i) :
    forwardCopyBytes count memory destination source p = memory p := by
  induction count generalizing memory destination source with
  | zero => rfl
  | succ n ih =>
    have first : p ≠ destination := by simpa using apart 0 (by omega)
    have remaining : ∀ i, i < n → p ≠ (destination + 1) + BitVec.ofNat 20 i := by
      intro i hi
      rw [← byte_offset_succ destination i]
      exact apart (i + 1) (by omega)
    change forwardCopyBytes n (storeByte memory destination (memory source))
      (destination + 1) (source + 1) p = memory p
    rw [ih _ _ _ remaining]
    simp only [storeByte, if_neg first]

/-- Forward copying with destination at or below source preserves the input
snapshot, even when the regions overlap. The bounds exclude bus wrap. -/
theorem forwardCopyBytes_byte (count : Nat) (memory : Memory) (destination source : Address)
    (order : destination.toNat ≤ source.toNat)
    (destinationBound : destination.toNat + count < 1048576)
    (sourceBound : source.toNat + count < 1048576)
    (i : Nat) (inside : i < count) :
    forwardCopyBytes count memory destination source (destination + BitVec.ofNat 20 i) =
      memory (source + BitVec.ofNat 20 i) := by
  induction count generalizing memory destination source i with
  | zero => omega
  | succ n ih =>
    have destinationNext : (destination + 1).toNat = destination.toNat + 1 := by
      simpa using byte_offset_toNat destination 1 (by omega)
    have sourceNext : (source + 1).toNat = source.toNat + 1 := by
      simpa using byte_offset_toNat source 1 (by omega)
    have orderNext : (destination + 1).toNat ≤ (source + 1).toNat := by
      rw [destinationNext, sourceNext]
      omega
    have destinationBoundNext : (destination + 1).toNat + n < 1048576 := by
      rw [destinationNext]
      omega
    have sourceBoundNext : (source + 1).toNat + n < 1048576 := by
      rw [sourceNext]
      omega
    cases i with
    | zero =>
      have apart : ∀ j, j < n → destination ≠ (destination + 1) + BitVec.ofNat 20 j := by
        intro j hj eq
        have number := congrArg BitVec.toNat eq
        have point := byte_offset_toNat (destination + 1) j (by omega)
        rw [point, destinationNext] at number
        omega
      have frame := forwardCopyBytes_frame n
        (storeByte memory destination (memory source)) (destination + 1) (source + 1) apart
      simpa only [forwardCopyBytes, address_zero, BitVec.add_zero,
        storeByte, ite_true] using frame
    | succ j =>
      have apart : (source + 1) + BitVec.ofNat 20 j ≠ destination := by
        intro eq
        have number := congrArg BitVec.toNat eq
        have point := byte_offset_toNat (source + 1) j (by omega)
        rw [point, sourceNext] at number
        omega
      change forwardCopyBytes n (storeByte memory destination (memory source))
        (destination + 1) (source + 1) (destination + BitVec.ofNat 20 (j + 1)) =
          memory (source + BitVec.ofNat 20 (j + 1))
      rw [byte_offset_succ destination j, byte_offset_succ source j,
        ih _ _ _ orderNext destinationBoundNext sourceBoundNext j (by omega)]
      simp only [storeByte, if_neg apart]

/-- Little-endian word fields are copied exactly by two consecutive byte stores. -/
theorem forwardCopyBytes_word (count : Nat) (memory : Memory) (destination source : Address)
    (order : destination.toNat ≤ source.toNat)
    (destinationBound : destination.toNat + count < 1048576)
    (sourceBound : source.toNat + count < 1048576)
    (i : Nat) (inside : i + 1 < count) :
    read16 (forwardCopyBytes count memory destination source) (destination + BitVec.ofNat 20 i) =
      read16 memory (source + BitVec.ofNat 20 i) := by
  simp only [read16, byte_offset_next]
  rw [forwardCopyBytes_byte count memory destination source order destinationBound sourceBound i (by omega),
    forwardCopyBytes_byte count memory destination source order destinationBound sourceBound (i + 1) inside]

/-- Data action of one MOVSB on the shared architectural State. IP advancement
belongs to the instruction executor. DF chooses the offset increment direction. -/
def movsbData (st : State) : State :=
  let value := st.memory (physical (st.segments .ds) (st.regs .si))
  let stored := setMemory st (storeByte st.memory
    (physical (st.segments .es) (st.regs .di)) value)
  let delta : Word := if st.flags.direction then -1 else 1
  setReg (setReg stored .si (st.regs .si + delta)) .di (st.regs .di + delta)

/-- No asynchronous transition is hidden in the REP data loop. Its eventual
use in an atomic instruction step requires the explicit no-intervention contract. -/
def repMovsbLoop : Nat → State → State
  | 0, st => st
  | n + 1, st => repMovsbLoop n (setReg (movsbData st) .cx (st.regs .cx - 1))

def repMovsbData (st : State) : State := repMovsbLoop (st.regs .cx).toNat st

theorem movsbData_flags (st : State) : (movsbData st).flags = st.flags := rfl

theorem movsbData_segments (st : State) : (movsbData st).segments = st.segments := rfl

theorem movsbData_forward_regs (st : State) (forward : st.flags.direction = false) (r : Reg) :
    (movsbData st).regs r = match r with
      | .si => st.regs .si + 1
      | .di => st.regs .di + 1
      | _ => st.regs r := by
  cases r <;> simp [movsbData, forward, setReg, setMemory]

theorem repMovsbLoop_flags (count : Nat) (st : State) :
    (repMovsbLoop count st).flags = st.flags := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih => exact (ih _).trans (movsbData_flags st)

theorem repMovsbLoop_segments (count : Nat) (st : State) :
    (repMovsbLoop count st).segments = st.segments := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih => exact (ih _).trans (movsbData_segments st)

theorem repMovsbData_flags (st : State) : (repMovsbData st).flags = st.flags :=
  repMovsbLoop_flags _ _

theorem repMovsbData_segments (st : State) : (repMovsbData st).segments = st.segments :=
  repMovsbLoop_segments _ _


private theorem word_next_toNat (offset : Word) (bound : offset.toNat + 1 < 65536) :
    (offset + 1).toNat = offset.toNat + 1 := by
  rw [word_one]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem physical_boot_next (offset : Word) (bound : offset.toNat + 1 < 65536) :
    physical 0x7c0 (offset + 1) = physical 0x7c0 offset + 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [physical_boot_toNat, word_next_toNat offset bound]
  have busBound : (physical 0x7c0 offset).toNat + 1 < 1048576 := by
    rw [physical_boot_toNat]
    omega
  rw [show (physical 0x7c0 offset + 1).toNat =
    (physical 0x7c0 offset).toNat + 1 from
      by simpa using byte_offset_toNat (physical 0x7c0 offset) 1 busBound]
  rw [physical_boot_toNat]
  omega

/-- The architectural REP data loop performs precisely the sequential RAM
stores above. Segment and offset bounds establish the physical successor
addresses; the equality does not assume a copied-memory postcondition. -/
theorem repMovsbLoop_memory (count : Nat) (st : State)
    (forward : st.flags.direction = false)
    (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceBound : (st.regs .si).toNat + count < 65536)
    (destinationBound : (st.regs .di).toNat + count < 65536) :
    (repMovsbLoop count st).memory = forwardCopyBytes count st.memory
      (physical 0x7c0 (st.regs .di)) (physical 0x7c0 (st.regs .si)) := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih =>
    let next := setReg (movsbData st) .cx (st.regs .cx - 1)
    have nextForward : next.flags.direction = false := forward
    have nextDs : next.segments .ds = 0x7c0 := ds
    have nextEs : next.segments .es = 0x7c0 := es
    have nextSi : next.regs .si = st.regs .si + 1 := by
      change (movsbData st).regs .si = st.regs .si + 1
      exact movsbData_forward_regs st forward .si
    have nextDi : next.regs .di = st.regs .di + 1 := by
      change (movsbData st).regs .di = st.regs .di + 1
      exact movsbData_forward_regs st forward .di
    have sourceNext : (next.regs .si).toNat = (st.regs .si).toNat + 1 := by
      rw [nextSi, word_next_toNat _ (by omega)]
    have destinationNext : (next.regs .di).toNat = (st.regs .di).toNat + 1 := by
      rw [nextDi, word_next_toNat _ (by omega)]
    have nextMemory : next.memory = storeByte st.memory
        (physical 0x7c0 (st.regs .di))
        (st.memory (physical 0x7c0 (st.regs .si))) := by
      change storeByte st.memory (physical (st.segments .es) (st.regs .di))
        (st.memory (physical (st.segments .ds) (st.regs .si))) = _
      rw [es, ds]
    change (repMovsbLoop n next).memory = _
    rw [ih next nextForward nextDs nextEs (by rw [sourceNext]; omega)
      (by rw [destinationNext]; omega), nextMemory, nextSi, nextDi,
      physical_boot_next _ (by omega), physical_boot_next _ (by omega)]
    rfl

/-- With enough CX iterations and no offset wrap, REP advances SI/DI by the
exact byte count, decrements CX by that count, and preserves other registers. -/
theorem repMovsbLoop_forward_regs (count : Nat) (st : State)
    (forward : st.flags.direction = false) (fuel : count ≤ (st.regs .cx).toNat)
    (sourceBound : (st.regs .si).toNat + count < 65536)
    (destinationBound : (st.regs .di).toNat + count < 65536) (r : Reg) :
    (repMovsbLoop count st).regs r = match r with
      | .si => BitVec.ofNat 16 ((st.regs .si).toNat + count)
      | .di => BitVec.ofNat 16 ((st.regs .di).toNat + count)
      | .cx => BitVec.ofNat 16 ((st.regs .cx).toNat - count)
      | _ => st.regs r := by
  induction count generalizing st with
  | zero => cases r <;> simp [repMovsbLoop]
  | succ n ih =>
    let next := setReg (movsbData st) .cx (st.regs .cx - 1)
    have nextForward : next.flags.direction = false := forward
    have nextSi : next.regs .si = st.regs .si + 1 := by
      change (movsbData st).regs .si = st.regs .si + 1
      exact movsbData_forward_regs st forward .si
    have nextDi : next.regs .di = st.regs .di + 1 := by
      change (movsbData st).regs .di = st.regs .di + 1
      exact movsbData_forward_regs st forward .di
    have sourceNext : (next.regs .si).toNat = (st.regs .si).toNat + 1 := by
      rw [nextSi, word_next_toNat _ (by omega)]
    have destinationNext : (next.regs .di).toNat = (st.regs .di).toNat + 1 := by
      rw [nextDi, word_next_toNat _ (by omega)]
    have countNext : (next.regs .cx).toNat = (st.regs .cx).toNat - 1 := by
      change (st.regs .cx - 1).toNat = _
      have bound := (st.regs .cx).isLt
      rw [word_one]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    change (repMovsbLoop n next).regs r = _
    rw [ih next nextForward (by rw [countNext]; omega)
      (by rw [sourceNext]; omega) (by rw [destinationNext]; omega)]
    cases r <;> simp only [sourceNext, destinationNext, countNext]
    all_goals try { congr 1; omega }
    all_goals simp [next, setReg, movsbData, setMemory]

/-- The actual REP count is the input CX word, so successful data execution
leaves CX zero. No termination or copied-memory conclusion is assumed. -/
theorem repMovsbData_cx_zero (st : State) (forward : st.flags.direction = false)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536) :
    (repMovsbData st).regs .cx = 0 := by
  simpa only [repMovsbData, Nat.sub_self, word_zero] using
    repMovsbLoop_forward_regs (st.regs .cx).toNat st forward (Nat.le_refl _)
      sourceBound destinationBound .cx


theorem repMovsbLoop_ip (count : Nat) (st : State) :
    (repMovsbLoop count st).ip = st.ip := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih => exact ih _

/-- Full REP data execution preserves original source words at the destination
when moving toward lower addresses, including overlapping scratch/destination
regions. Four-byte heap cells use this twice, at offsets 4*i and 4*i+2. -/
theorem repMovsbData_word (st : State) (forward : st.flags.direction = false)
    (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (order : (st.regs .di).toNat ≤ (st.regs .si).toNat)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536)
    (i : Nat) (inside : i + 1 < (st.regs .cx).toNat) :
    read16 (repMovsbData st).memory
      (physical 0x7c0 (st.regs .di) + BitVec.ofNat 20 i) =
    read16 st.memory (physical 0x7c0 (st.regs .si) + BitVec.ofNat 20 i) := by
  rw [repMovsbData, repMovsbLoop_memory _ st forward ds es sourceBound destinationBound]
  apply forwardCopyBytes_word
  · rw [physical_boot_toNat, physical_boot_toNat]
    omega
  · rw [physical_boot_toNat]
    omega
  · rw [physical_boot_toNat]
    omega
  · exact inside

/-- Bytes outside the actual destination footprint survive the full REP loop,
with no assumption that source and destination are disjoint. -/
theorem repMovsbData_frame (st : State) (forward : st.flags.direction = false)
    (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceBound : (st.regs .si).toNat + (st.regs .cx).toNat < 65536)
    (destinationBound : (st.regs .di).toNat + (st.regs .cx).toNat < 65536)
    {p : Address} (apart : ∀ i, i < (st.regs .cx).toNat →
      p ≠ physical 0x7c0 (st.regs .di) + BitVec.ofNat 20 i) :
    (repMovsbData st).memory p = st.memory p := by
  rw [repMovsbData, repMovsbLoop_memory _ st forward ds es sourceBound destinationBound]
  exact forwardCopyBytes_frame _ _ _ _ apart

end SectorLisp.X86

#print axioms SectorLisp.X86.forwardCopyBytes_frame
#print axioms SectorLisp.X86.forwardCopyBytes_byte
#print axioms SectorLisp.X86.forwardCopyBytes_word
#print axioms SectorLisp.X86.movsbData_flags
#print axioms SectorLisp.X86.movsbData_segments
#print axioms SectorLisp.X86.movsbData_forward_regs
#print axioms SectorLisp.X86.repMovsbLoop_flags
#print axioms SectorLisp.X86.repMovsbLoop_segments
#print axioms SectorLisp.X86.repMovsbData_flags
#print axioms SectorLisp.X86.repMovsbData_segments

#print axioms SectorLisp.X86.repMovsbLoop_memory
#print axioms SectorLisp.X86.repMovsbLoop_forward_regs
#print axioms SectorLisp.X86.repMovsbData_cx_zero

#print axioms SectorLisp.X86.repMovsbLoop_ip
#print axioms SectorLisp.X86.repMovsbData_word
#print axioms SectorLisp.X86.repMovsbData_frame
