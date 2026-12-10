import SectorLisp.Intel8086.ControlFlow

namespace SectorLisp.Intel8086
namespace ConditionalTransferManual

/-- Independent two-input XOR truth table for printed Table2-15, PDF69,
printed2-46. This is not defined using the canonical comparison expression. -/
def manualXor : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

/-- Literal flag predicates, not numerical signed/unsigned comparison
assumptions. Table2-15 has eighteen displayed rows but sixteen encodings:
JC duplicates JB/JNAE and JNC duplicates JAE/JNB. The source's signed/unsigned
interpretation belongs to the preceding comparison, not this flags theorem. -/
def manualPredicate (flags : Flags) : Condition → Prop
  | .o => flags.overflow = true
  | .no => flags.overflow = false
  | .b => flags.carry = true
  | .ae => flags.carry = false
  | .e => flags.zero = true
  | .ne => flags.zero = false
  | .be => (flags.carry || flags.zero) = true
  | .a => (flags.carry || flags.zero) = false
  | .s => flags.sign = true
  | .ns => flags.sign = false
  | .p => flags.parity = true
  | .np => flags.parity = false
  | .l => manualXor flags.sign flags.overflow = true
  | .ge => manualXor flags.sign flags.overflow = false
  | .le => (manualXor flags.sign flags.overflow || flags.zero) = true
  | .g => (manualXor flags.sign flags.overflow || flags.zero) = false

/-- Table2-15 JO: literal predicate for arbitrary flags. -/
theorem o_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .o = true ↔ flags.overflow = true := by
  rfl

/-- Table2-15 JNO: literal predicate for arbitrary flags. -/
theorem no_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .no = true ↔ flags.overflow = false := by
  cases overflowValue : flags.overflow <;>
    simp [ControlFlow.conditionHolds, manualXor, overflowValue]

/-- Table2-15 JB/JNAE; JC: literal predicate for arbitrary flags. -/
theorem b_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .b = true ↔ flags.carry = true := by
  rfl

/-- Table2-15 JAE/JNB; JNC: literal predicate for arbitrary flags. -/
theorem ae_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .ae = true ↔ flags.carry = false := by
  cases carryValue : flags.carry <;>
    simp [ControlFlow.conditionHolds, manualXor, carryValue]

/-- Table2-15 JE/JZ: literal predicate for arbitrary flags. -/
theorem e_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .e = true ↔ flags.zero = true := by
  rfl

/-- Table2-15 JNE/JNZ: literal predicate for arbitrary flags. -/
theorem ne_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .ne = true ↔ flags.zero = false := by
  cases zeroValue : flags.zero <;>
    simp [ControlFlow.conditionHolds, manualXor, zeroValue]

/-- Table2-15 JBE/JNA: literal predicate for arbitrary flags. -/
theorem be_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .be = true ↔ (flags.carry || flags.zero) = true := by
  rfl

/-- Table2-15 JA/JNBE: literal predicate for arbitrary flags. -/
theorem a_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .a = true ↔ (flags.carry || flags.zero) = false := by
  cases carryValue : flags.carry <;> cases zeroValue : flags.zero <;>
    simp [ControlFlow.conditionHolds, manualXor, carryValue, zeroValue]

/-- Table2-15 JS: literal predicate for arbitrary flags. -/
theorem s_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .s = true ↔ flags.sign = true := by
  rfl

/-- Table2-15 JNS: literal predicate for arbitrary flags. -/
theorem ns_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .ns = true ↔ flags.sign = false := by
  cases signValue : flags.sign <;>
    simp [ControlFlow.conditionHolds, manualXor, signValue]

/-- Table2-15 JP/JPE: literal predicate for arbitrary flags. -/
theorem p_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .p = true ↔ flags.parity = true := by
  rfl

/-- Table2-15 JNP/JPO: literal predicate for arbitrary flags. -/
theorem np_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .np = true ↔ flags.parity = false := by
  cases parityValue : flags.parity <;>
    simp [ControlFlow.conditionHolds, manualXor, parityValue]

/-- Table2-15 JL/JNGE: literal predicate for arbitrary flags. -/
theorem l_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .l = true ↔ manualXor flags.sign flags.overflow = true := by
  cases signValue : flags.sign <;> cases overflowValue : flags.overflow <;>
    simp [ControlFlow.conditionHolds, manualXor, signValue, overflowValue]

/-- Table2-15 JGE/JNL: literal predicate for arbitrary flags. -/
theorem ge_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .ge = true ↔ manualXor flags.sign flags.overflow = false := by
  cases signValue : flags.sign <;> cases overflowValue : flags.overflow <;>
    simp [ControlFlow.conditionHolds, manualXor, signValue, overflowValue]

/-- Table2-15 JLE/JNG: literal predicate for arbitrary flags. -/
theorem le_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .le = true ↔ (manualXor flags.sign flags.overflow || flags.zero) = true := by
  cases signValue : flags.sign <;> cases overflowValue : flags.overflow <;> cases zeroValue : flags.zero <;>
    simp [ControlFlow.conditionHolds, manualXor, signValue, overflowValue, zeroValue]

/-- Table2-15 JG/JNLE: literal predicate for arbitrary flags. -/
theorem g_correspondence (flags : Flags) :
    ControlFlow.conditionHolds flags .g = true ↔ (manualXor flags.sign flags.overflow || flags.zero) = false := by
  cases signValue : flags.sign <;> cases overflowValue : flags.overflow <;> cases zeroValue : flags.zero <;>
    simp [ControlFlow.conditionHolds, manualXor, signValue, overflowValue, zeroValue]

/-- Universal correspondence: quantification ranges over every Flags
record and every one of the sixteen canonical encoded conditions. The small
Boolean case proofs above discharge exhaustive logic, not selected test data. -/
theorem all_flags_all_conditions (flags : Flags) (condition : Condition) :
    ControlFlow.conditionHolds flags condition = true ↔ manualPredicate flags condition := by
  cases condition with
  | o => exact o_correspondence flags
  | no => exact no_correspondence flags
  | b => exact b_correspondence flags
  | ae => exact ae_correspondence flags
  | e => exact e_correspondence flags
  | ne => exact ne_correspondence flags
  | be => exact be_correspondence flags
  | a => exact a_correspondence flags
  | s => exact s_correspondence flags
  | ns => exact ns_correspondence flags
  | p => exact p_correspondence flags
  | np => exact np_correspondence flags
  | l => exact l_correspondence flags
  | ge => exact ge_correspondence flags
  | le => exact le_correspondence flags
  | g => exact g_correspondence flags

/-- The two extra displayed rows are aliases, not additional encoded cases. -/
theorem jc_alias (flags : Flags) :
    ControlFlow.conditionHolds flags .b = true ↔ flags.carry = true := b_correspondence flags

theorem jnc_alias (flags : Flags) :
    ControlFlow.conditionHolds flags .ae = true ↔ flags.carry = false := ae_correspondence flags

/- This closes only the Table2-15 predicate correspondence once remote host checks
it. Jcc displacement decoding, sequential/taken IP, queue reinitialization,
preceding arithmetic/CMP flags, device timing and global instruction dispatch
are separate obligations. The literal table's aliases/wording are preserved;
no contradiction from another manual page is silently reconciled here. -/

end ConditionalTransferManual
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ConditionalTransferManual.o_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.no_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.b_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.ae_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.e_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.ne_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.be_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.a_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.s_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.ns_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.p_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.np_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.l_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.ge_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.le_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.g_correspondence
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.all_flags_all_conditions
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.jc_alias
#print axioms SectorLisp.Intel8086.ConditionalTransferManual.jnc_alias
