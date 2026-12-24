import SlispCompiler.Types

namespace SlispCompiler.Wasm

open SectorLisp

/-- The generic runtime uses unsigned 32-bit words. Atom offsets occupy the
lower 32768 values; cell indices are encoded as 32768 + 4 * index. -/
def Encodable : Ptr → Prop
  | .atom s => s < 32768
  | .cell a => 32768 + 4 * a < 4294967296

/-- The physical address used by runtime-core.wat's addr/alloc routines. -/
def cellAddress (a : Nat) : Nat := 65536 + 8 * a

/-- Typed decoding of a raw runtime value. This does not assume that a
decoded cell is allocated; that separate memory-domain obligation is explicit. -/
def decodePointer (n : Nat) : Option Ptr :=
  if n < 32768 then some (.atom n)
  else if n < 4294967296 ∧ (n - 32768) % 4 = 0 then
    some (.cell ((n - 32768) / 4))
  else none

theorem pointerWord_lt_u32 {p : Ptr} (h : Encodable p) :
    pointerWord p < 4294967296 := by
  cases p with
  | atom s => simp only [Encodable, pointerWord] at *; omega
  | cell a => exact h

theorem atom_tag {s : Nat} (h : Encodable (.atom s)) :
    pointerWord (.atom s) < 32768 := h

theorem cell_tag (a : Nat) :
    32768 ≤ pointerWord (.cell a) := by
  simp only [pointerWord]
  omega

theorem cell_index (a : Nat) :
    (pointerWord (.cell a) - 32768) / 4 = a := by
  simp [pointerWord, Nat.add_sub_cancel_left]

theorem cell_alignment (a : Nat) :
    (pointerWord (.cell a) - 32768) % 4 = 0 := by
  simp [pointerWord, Nat.add_sub_cancel_left]

theorem decode_pointerWord {p : Ptr} (h : Encodable p) :
    decodePointer (pointerWord p) = some p := by
  cases p with
  | atom s =>
    have bound : s < 32768 := h
    simp [decodePointer, pointerWord, bound]
  | cell a =>
    have bound : 32768 + 4 * a < 4294967296 := h
    simp [decodePointer, pointerWord, bound, Nat.add_sub_cancel_left]

theorem pointerWord_injective {p q : Ptr} (hp : Encodable p) (hq : Encodable q)
    (same : pointerWord p = pointerWord q) : p = q := by
  have : some p = some q := (decode_pointerWord hp).symm.trans
    ((congrArg decodePointer same).trans (decode_pointerWord hq))
  exact Option.some.inj this

/-- The representation carried by i32 locals, globals and heap fields. -/
def runtimeWord (p : Ptr) : BitVec 32 := BitVec.ofNat 32 (pointerWord p)

theorem runtimeWord_toNat {p : Ptr} (h : Encodable p) :
    (runtimeWord p).toNat = pointerWord p := by
  simp only [runtimeWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (pointerWord_lt_u32 h)

theorem runtimeWord_injective {p q : Ptr} (hp : Encodable p) (hq : Encodable q)
    (same : runtimeWord p = runtimeWord q) : p = q := by
  apply pointerWord_injective hp hq
  simpa only [runtimeWord_toNat hp, runtimeWord_toNat hq] using
    congrArg BitVec.toNat same

theorem decode_runtimeWord {p : Ptr} (h : Encodable p) :
    decodePointer (runtimeWord p).toNat = some p := by
  rw [runtimeWord_toNat h]
  exact decode_pointerWord h

/-- The physical eight-byte cells preserve the source's two four-byte
fields. This is the exact address formula in the runtime, not an assumed
machine execution or a source-evaluation correctness premise. -/
theorem cell_address_from_pointer (a : Nat) :
    65536 + 2 * (pointerWord (.cell a) - 32768) = cellAddress a := by
  simp [pointerWord, cellAddress, Nat.add_sub_cancel_left]
  omega

theorem cell_address_injective {a b : Nat} (h : cellAddress a = cellAddress b) :
    a = b := by
  simp only [cellAddress] at h
  omega

theorem cell_fields_disjoint {a b : Nat} (h : a ≠ b) :
    cellAddress a + 7 < cellAddress b ∨ cellAddress b + 7 < cellAddress a := by
  simp only [cellAddress]
  omega

end SlispCompiler.Wasm

#print axioms SlispCompiler.Wasm.decode_pointerWord
#print axioms SlispCompiler.Wasm.pointerWord_injective
#print axioms SlispCompiler.Wasm.runtimeWord_injective
#print axioms SlispCompiler.Wasm.cell_address_from_pointer
#print axioms SlispCompiler.Wasm.cell_fields_disjoint
