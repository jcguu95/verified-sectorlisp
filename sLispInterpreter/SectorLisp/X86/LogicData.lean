import SectorLisp.X86.Core

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Logical instructions define CF/OF/PF/ZF/SF and leave AF undefined.
The arbitrary AF parameter is explicit; it is not fixed, retained by fiat,
or inferred from a Lisp result. Control flags retain their actual values. -/
def wordLogicFlags (result : Word) (old : Flags) (auxiliary : Bool) : Flags :=
  {old with
    carry := false
    overflow := false
    parity := evenParity result
    zero := result == 0
    sign := decide (32768 ≤ result.toNat)
    auxiliary := auxiliary}

def byteLogicFlags (result : Byte) (old : Flags) (auxiliary : Bool) : Flags :=
  {old with
    carry := false
    overflow := false
    parity := evenByteParity result
    zero := result == 0
    sign := decide (128 ≤ result.toNat)
    auxiliary := auxiliary}

def wordTestData (st : State) (left right : Word) (auxiliary : Bool) : State :=
  setFlags st (wordLogicFlags (left &&& right) st.flags auxiliary)

def byteTestData (st : State) (left right : Byte) (auxiliary : Bool) : State :=
  setFlags st (byteLogicFlags (left &&& right) st.flags auxiliary)

def wordXorData (st : State) (destination : Reg) (source : Word) (auxiliary : Bool) : State :=
  let result := st.regs destination ^^^ source
  setFlags (setReg st destination result) (wordLogicFlags result st.flags auxiliary)

def byteXorData (st : State) (destination : ByteReg) (source : Byte) (auxiliary : Bool) : State :=
  let result := readByteReg st destination ^^^ source
  setFlags (writeByteReg st destination result) (byteLogicFlags result st.flags auxiliary)

/-- All architecturally defined flags agree for the two allowed AF choices.
This is not an assumption that AF is unobservable during BIOS execution. -/
def FlagsExceptAuxiliary (left right : Flags) : Prop :=
  left.carry = right.carry ∧ left.parity = right.parity ∧
  left.zero = right.zero ∧ left.sign = right.sign ∧ left.overflow = right.overflow ∧
  left.direction = right.direction ∧ left.interrupt = right.interrupt ∧ left.trap = right.trap

theorem wordLogicFlags_auxiliary (result : Word) (old : Flags) (a b : Bool) :
    FlagsExceptAuxiliary (wordLogicFlags result old a) (wordLogicFlags result old b) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem byteLogicFlags_auxiliary (result : Byte) (old : Flags) (a b : Bool) :
    FlagsExceptAuxiliary (byteLogicFlags result old a) (byteLogicFlags result old b) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem wordTestData_frame (st : State) (x y : Word) (auxiliary : Bool) :
    (wordTestData st x y auxiliary).regs = st.regs ∧
    (wordTestData st x y auxiliary).memory = st.memory ∧
    (wordTestData st x y auxiliary).segments = st.segments ∧
    (wordTestData st x y auxiliary).ip = st.ip := ⟨rfl,rfl,rfl,rfl⟩

theorem byteTestData_frame (st : State) (x y : Byte) (auxiliary : Bool) :
    (byteTestData st x y auxiliary).regs = st.regs ∧
    (byteTestData st x y auxiliary).memory = st.memory ∧
    (byteTestData st x y auxiliary).segments = st.segments ∧
    (byteTestData st x y auxiliary).ip = st.ip := ⟨rfl,rfl,rfl,rfl⟩

/-- XOR's data result does not depend on the undefined flag. The exact
register and byte-write frames remain available for the evaluator proof. -/
theorem wordXorData_auxiliary (st : State) (destination : Reg) (source : Word) (a b : Bool) :
    (wordXorData st destination source a).regs = (wordXorData st destination source b).regs ∧
    (wordXorData st destination source a).memory = st.memory ∧
    (wordXorData st destination source a).segments = st.segments ∧
    (wordXorData st destination source a).ip = st.ip ∧
    FlagsExceptAuxiliary (wordXorData st destination source a).flags
      (wordXorData st destination source b).flags :=
  ⟨rfl,rfl,rfl,rfl,wordLogicFlags_auxiliary _ _ _ _⟩

theorem byteXorData_auxiliary (st : State) (destination : ByteReg) (source : Byte) (a b : Bool) :
    (byteXorData st destination source a).regs = (byteXorData st destination source b).regs ∧
    (byteXorData st destination source a).memory = st.memory ∧
    (byteXorData st destination source a).segments = st.segments ∧
    (byteXorData st destination source a).ip = st.ip ∧
    FlagsExceptAuxiliary (byteXorData st destination source a).flags
      (byteXorData st destination source b).flags :=
  ⟨rfl,rfl,rfl,rfl,byteLogicFlags_auxiliary _ _ _ _⟩

/-- INC/DEC use their defined arithmetic flags, except that CF is retained.
Unlike logical instructions, their auxiliary carry flag is fully defined. -/
def incWordData (st : State) (destination : Reg) : State :=
  let old := st.regs destination
  let changed := setReg st destination (old+1)
  setFlags changed {aluFlags .add old 1 st.flags with carry := st.flags.carry}

def decWordData (st : State) (destination : Reg) : State :=
  let old := st.regs destination
  let changed := setReg st destination (old-1)
  setFlags changed {aluFlags .sub old 1 st.flags with carry := st.flags.carry}

theorem incWordData_control (st : State) (destination : Reg) :
    (incWordData st destination).flags.carry = st.flags.carry ∧
    (incWordData st destination).flags.direction = st.flags.direction ∧
    (incWordData st destination).flags.interrupt = st.flags.interrupt ∧
    (incWordData st destination).flags.trap = st.flags.trap := ⟨rfl,rfl,rfl,rfl⟩

theorem decWordData_control (st : State) (destination : Reg) :
    (decWordData st destination).flags.carry = st.flags.carry ∧
    (decWordData st destination).flags.direction = st.flags.direction ∧
    (decWordData st destination).flags.interrupt = st.flags.interrupt ∧
    (decWordData st destination).flags.trap = st.flags.trap := ⟨rfl,rfl,rfl,rfl⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.wordLogicFlags_auxiliary
#print axioms SectorLisp.X86.byteLogicFlags_auxiliary
#print axioms SectorLisp.X86.wordTestData_frame
#print axioms SectorLisp.X86.byteTestData_frame
#print axioms SectorLisp.X86.wordXorData_auxiliary
#print axioms SectorLisp.X86.byteXorData_auxiliary
#print axioms SectorLisp.X86.incWordData_control
#print axioms SectorLisp.X86.decWordData_control
