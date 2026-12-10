import SectorLisp.X86.State

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The architectural byte-register encoding shares the eight word registers
in State; writing AL/AH updates the corresponding half of AX. -/
inductive ByteReg where
  | al | cl | dl | bl | ah | ch | dh | bh
  deriving DecidableEq, Repr

def byteRegOfCode (code : Nat) : ByteReg :=
  match code % 8 with
  | 0 => .al | 1 => .cl | 2 => .dl | 3 => .bl
  | 4 => .ah | 5 => .ch | 6 => .dh | _ => .bh

def byteRegWord : ByteReg → Reg
  | .al | .ah => .ax
  | .cl | .ch => .cx
  | .dl | .dh => .dx
  | .bl | .bh => .bx

def byteRegHigh : ByteReg → Bool
  | .ah | .ch | .dh | .bh => true
  | _ => false

def pairedByteReg : ByteReg → ByteReg
  | .al => .ah | .ah => .al
  | .cl => .ch | .ch => .cl
  | .dl => .dh | .dh => .dl
  | .bl => .bh | .bh => .bl

def readByteReg (st : State) (r : ByteReg) : Byte :=
  BitVec.ofNat 8 ((st.regs (byteRegWord r)).toNat / if byteRegHigh r then 256 else 1)

def writeByteReg (st : State) (r : ByteReg) (value : Byte) : State :=
  let old := (st.regs (byteRegWord r)).toNat
  let combined := if byteRegHigh r then old % 256 + 256 * value.toNat
    else value.toNat + 256 * (old / 256)
  setReg st (byteRegWord r) (BitVec.ofNat 16 combined)

theorem readByteReg_write_same (st : State) (r : ByteReg) (value : Byte) :
    readByteReg (writeByteReg st r value) r = value := by
  have valueBound := value.isLt
  have oldBound := (st.regs (byteRegWord r)).isLt
  cases r <;> apply BitVec.eq_of_toNat_eq <;>
    simp [readByteReg, writeByteReg, byteRegWord, byteRegHigh, setReg,
      BitVec.toNat_ofNat] <;> omega

theorem readByteReg_write_paired (st : State) (r : ByteReg) (value : Byte) :
    readByteReg (writeByteReg st r value) (pairedByteReg r) =
      readByteReg st (pairedByteReg r) := by
  have valueBound := value.isLt
  have oldBound := (st.regs (byteRegWord r)).isLt
  cases r <;> apply BitVec.eq_of_toNat_eq <;>
    simp [readByteReg, writeByteReg, pairedByteReg, byteRegWord, byteRegHigh,
      setReg, BitVec.toNat_ofNat] <;> omega

theorem writeByteReg_other_word (st : State) (r : ByteReg) (value : Byte)
    (q : Reg) (apart : q ≠ byteRegWord r) :
    (writeByteReg st r value).regs q = st.regs q := by
  simp only [writeByteReg, setReg, if_neg apart]

theorem writeByteReg_memory (st : State) (r : ByteReg) (value : Byte) :
    (writeByteReg st r value).memory = st.memory := rfl

theorem writeByteReg_segments (st : State) (r : ByteReg) (value : Byte) :
    (writeByteReg st r value).segments = st.segments := rfl

theorem writeByteReg_flags (st : State) (r : ByteReg) (value : Byte) :
    (writeByteReg st r value).flags = st.flags := rfl

inductive ByteAluOperation where
  | add | sub | cmp
  deriving DecidableEq, Repr

def byteAluResult (op : ByteAluOperation) (x y : Byte) : Byte :=
  match op with
  | .add => x + y
  | .sub | .cmp => x - y

def evenByteParity (value : Byte) : Bool :=
  ((List.range 8).filter (fun i => value.toNat / 2^i % 2 == 1)).length % 2 == 0

/-- The six defined status flags of byte ADD/SUB/CMP, with 8-bit overflow
thresholds. Direction, interrupt and trap flags are retained. -/
def byteAluFlags (op : ByteAluOperation) (x y : Byte) (old : Flags) : Flags :=
  let result := byteAluResult op x y
  let sx := decide (128 ≤ x.toNat)
  let sy := decide (128 ≤ y.toNat)
  let sr := decide (128 ≤ result.toNat)
  {old with
    carry := match op with
      | .add => decide (256 ≤ x.toNat + y.toNat)
      | .sub | .cmp => decide (x.toNat < y.toNat)
    parity := evenByteParity result
    auxiliary := match op with
      | .add => decide (16 ≤ x.toNat % 16 + y.toNat % 16)
      | .sub | .cmp => decide (x.toNat % 16 < y.toNat % 16)
    zero := result == 0
    sign := sr
    overflow := match op with
      | .add => (sx == sy) && (sr != sx)
      | .sub | .cmp => (sx != sy) && (sr != sx)}

/-- Data action only. The Core executor will advance IP for a decoded byte
instruction; these operations contain no Lisp semantics or GC assumptions. -/
def byteAluData (st : State) (op : ByteAluOperation) (destination : ByteReg) (source : Byte) : State :=
  let x := readByteReg st destination
  let changed := if op = .cmp then st else writeByteReg st destination (byteAluResult op x source)
  {changed with flags := byteAluFlags op x source st.flags}

theorem byte_cmp_carry (x y : Byte) (old : Flags) :
    (byteAluFlags .cmp x y old).carry = true ↔ x.toNat < y.toNat := by
  simp [byteAluFlags]

theorem byte_add_carry (x y : Byte) (old : Flags) :
    (byteAluFlags .add x y old).carry = true ↔ 256 ≤ x.toNat + y.toNat := by
  simp [byteAluFlags]

theorem byteAlu_control_flags (op : ByteAluOperation) (x y : Byte) (old : Flags) :
    (byteAluFlags op x y old).direction = old.direction ∧
    (byteAluFlags op x y old).interrupt = old.interrupt ∧
    (byteAluFlags op x y old).trap = old.trap := ⟨rfl,rfl,rfl⟩

theorem byte_cmp_registers (st : State) (destination : ByteReg) (source : Byte) :
    (byteAluData st .cmp destination source).regs = st.regs := rfl

theorem byteAlu_memory (st : State) (op : ByteAluOperation) (destination : ByteReg) (source : Byte) :
    (byteAluData st op destination source).memory = st.memory := by
  unfold byteAluData
  split <;> rfl

theorem byteAlu_segments (st : State) (op : ByteAluOperation) (destination : ByteReg) (source : Byte) :
    (byteAluData st op destination source).segments = st.segments := by
  unfold byteAluData
  split <;> rfl

theorem byteAlu_ip (st : State) (op : ByteAluOperation) (destination : ByteReg) (source : Byte) :
    (byteAluData st op destination source).ip = st.ip := by
  unfold byteAluData
  split <;> rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.readByteReg_write_same
#print axioms SectorLisp.X86.readByteReg_write_paired
#print axioms SectorLisp.X86.writeByteReg_other_word
#print axioms SectorLisp.X86.writeByteReg_memory
#print axioms SectorLisp.X86.writeByteReg_segments
#print axioms SectorLisp.X86.writeByteReg_flags
#print axioms SectorLisp.X86.byte_cmp_carry
#print axioms SectorLisp.X86.byte_add_carry
#print axioms SectorLisp.X86.byteAlu_control_flags
#print axioms SectorLisp.X86.byte_cmp_registers
#print axioms SectorLisp.X86.byteAlu_memory
#print axioms SectorLisp.X86.byteAlu_segments

#print axioms SectorLisp.X86.byteAlu_ip
