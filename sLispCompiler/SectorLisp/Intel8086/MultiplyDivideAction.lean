import SectorLisp.Intel8086.MultiplyDivide

namespace SectorLisp.Intel8086.MultiplyDivideAction

open MultiplyDivide

/-- A data exception request, not a final architectural state or a promise
that any firmware/handler returns. The controller supplies instruction-boundary
IP policy and type-0 interrupt entry; this layer never advances IP. -/
inductive DataException where
  | divideError

inductive DataOutcome where
  | completed (after : ArchitecturalState)
  | exception (request : DataException)

def exceptionVector : DataException → Byte
  | .divideError => 0

def accumulator (width : Width) (st : ArchitecturalState) : Value width :=
  match width with
  | .byte => SectorLisp.X86.readByteReg st .al
  | .word => st.regs .ax

def dividend (width : Width) (st : ArchitecturalState) : BitVec (2 * width.bits) :=
  match width with
  | .byte => st.regs .ax
  | .word => BitVec.ofNat 32 (65536*(st.regs .dx).toNat + (st.regs .ax).toNat)

/-- Byte multiplication writes AH:AL together. Word multiplication writes
DX:AX. A register source is already read before this action, so overlap with
AX/DX cannot accidentally substitute a newly written operand. -/
def writeProduct (width : Width) (st : ArchitecturalState)
    (product : Product width) : ArchitecturalState :=
  match width with
  | .byte =>
    let changed := SectorLisp.X86.setReg st .ax
      (BitVec.ofNat 16 (256*product.high.toNat + product.low.toNat))
    {changed with flags := product.flags}
  | .word =>
    let changed := SectorLisp.X86.setReg (SectorLisp.X86.setReg st .ax product.low)
      .dx product.high
    {changed with flags := product.flags}

def writeQuotient (width : Width) (st : ArchitecturalState)
    (quotient remainder : Value width) (flags : Flags) : ArchitecturalState :=
  match width with
  | .byte =>
    let changed := SectorLisp.X86.setReg st .ax
      (BitVec.ofNat 16 (256*remainder.toNat + quotient.toNat))
    {changed with flags := flags}
  | .word =>
    let changed := SectorLisp.X86.setReg (SectorLisp.X86.setReg st .ax quotient)
      .dx remainder
    {changed with flags := flags}

def finishDivision (width : Width) (st : ArchitecturalState) :
    DivisionOutcome width → DataOutcome
  | .quotient quotient remainder flags =>
      .completed (writeQuotient width st quotient remainder flags)
  | .divideError => .exception .divideError

/-- The signed minimum is explicit documentary profile data; the literal
1979 wrapper below does not silently select later x86's negative endpoint.
All undefined status choices are supplied independently; control flags are
preserved by the pure arithmetic kernels. -/
def executeWithSignedMinimum (operation : MultiplyDivideOperation) (width : Width)
    (minimum : Int) (st : ArchitecturalState) (source : Value width)
    (undefinedFlags : Flags) : DataOutcome :=
  match operation with
  | .mul => .completed (writeProduct width st
      (unsignedMultiply width (accumulator width st) source st.flags undefinedFlags))
  | .imul => .completed (writeProduct width st
      (signedMultiply width (accumulator width st) source st.flags undefinedFlags))
  | .div => finishDivision width st
      (unsignedDivide width (dividend width st) source st.flags undefinedFlags)
  | .idiv => finishDivision width st
      (signedDivideWithMinimum width minimum (dividend width st) source st.flags undefinedFlags)

def executeManual1979 (operation : MultiplyDivideOperation) (width : Width)
    (st : ArchitecturalState) (source : Value width) (undefinedFlags : Flags) : DataOutcome :=
  executeWithSignedMinimum operation width
    (1 - (Arithmetic.modulus width / 2 : Int)) st source undefinedFlags

theorem writeProduct_frame (width : Width) (st : ArchitecturalState)
    (product : Product width) :
    (writeProduct width st product).memory = st.memory ∧
    (writeProduct width st product).segments = st.segments ∧
    (writeProduct width st product).ip = st.ip := by
  cases width <;> exact ⟨rfl,rfl,rfl⟩

theorem writeQuotient_frame (width : Width) (st : ArchitecturalState)
    (quotient remainder : Value width) (flags : Flags) :
    (writeQuotient width st quotient remainder flags).memory = st.memory ∧
    (writeQuotient width st quotient remainder flags).segments = st.segments ∧
    (writeQuotient width st quotient remainder flags).ip = st.ip := by
  cases width <;> exact ⟨rfl,rfl,rfl⟩

end SectorLisp.Intel8086.MultiplyDivideAction

#print axioms SectorLisp.Intel8086.MultiplyDivideAction.writeProduct_frame
#print axioms SectorLisp.Intel8086.MultiplyDivideAction.writeQuotient_frame
