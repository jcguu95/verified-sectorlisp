import SectorLisp.Intel8086.TimingReferenceData
import SectorLisp.Intel8086.Decode
import SectorLisp.Intel8086.InterruptControl

namespace SectorLisp.Intel8086.TimingRows

inductive LookupError where
  | decodeFailed (error : DecodeError)
  | unresolved (reason : String)
  | documentaryConflict (row : ReferenceRow)

structure ClassifiedRow where
  decoded : Decoded
  opcode : Byte
  row : ReferenceRow
  prefixRows : List ReferenceRow

private def checkedReference (family : Family) (form : Form) :
    Except LookupError ReferenceRow :=
  match findReference family form with
  | some row => .ok row
  | none => .error (.unresolved "actual encoded family/form has no Table2-21 source row")

private def aluFamily : AluOperation → Family
  | .add => .ADD | .adc => .ADC | .sub => .SUB | .sbb => .SBB
  | .cmp => .CMP | .and => .AND | .or => .OR | .xor => .XOR

private def adjustFamily : AdjustOperation → Family
  | .aaa => .AAA | .aad => .AAD | .aam => .AAM | .aas => .AAS
  | .daa => .DAA | .das => .DAS | .cbw => .CBW | .cwd => .CWD

private def flagFamily : FlagOperation → Family
  | .clc => .CLC | .cmc => .CMC | .stc => .STC | .cld => .CLD
  | .std => .STD | .cli => .CLI | .sti => .STI | .lahf => .LAHF
  | .sahf => .SAHF | .pushf => .PUSHF | .popf => .POPF

private def conditionFamily : Condition → Family
  | .o => .JO | .no => .JNO | .b => .JB | .ae => .JAE
  | .e => .JE | .ne => .JNE | .be => .JBE | .a => .JA
  | .s => .JS | .ns => .JNS | .p => .JP | .np => .JNP
  | .l => .JL | .ge => .JGE | .le => .JLE | .g => .JG

private def loopFamily : LoopCondition → Family
  | .ne => .LOOPNE | .e => .LOOPE | .always => .LOOP | .cxZero => .JCXZ

private def multiplyFamily : MultiplyDivideOperation → Family
  | .mul => .MUL | .imul => .IMUL | .div => .DIV | .idiv => .IDIV

private def shiftFamily : ShiftRotateOperation → Family
  | .rol => .ROL | .ror => .ROR | .rcl => .RCL | .rcr => .RCR
  | .shl => .SAL_SHL | .shr => .SHR | .sar => .SAR

private def stringFamily : StringOperation → Family
  | .movs => .MOVS | .cmps => .CMPS | .stos => .STOS | .lods => .LODS | .scas => .SCAS

private def binaryForm {width : Width} (destination : Operand width)
    (source : Source width) (accumulatorEncoding : Bool) : Except LookupError Form :=
  match destination, source with
  | .reg _, .operand (.reg _) => .ok .register_register
  | .reg _, .operand (.mem _) => .ok .register_memory
  | .mem _, .operand (.reg _) => .ok .memory_register
  | .mem _, .operand (.mem _) => .error (.unresolved "memory-memory form is not Table2-21 ALU/MOV form")
  | .reg _, .immediate _ => .ok (if accumulatorEncoding then .accumulator_immediate else .register_immediate)
  | .mem _, .immediate _ => .ok .memory_immediate

private def widthOperandForm : (width : Width) → Operand width → Form
  | .byte, .reg _ => .reg8 | .word, .reg _ => .reg16
  | .byte, .mem _ => .mem8 | .word, .mem _ => .mem16

private def memoryOrRegister {width : Width} : Operand width → Form
  | .reg _ => .register | .mem _ => .memory

private def shiftForm {width : Width} (operand : Operand width) : ShiftCount → Form
  | .one => match operand with | .reg _ => .register_1 | .mem _ => .memory_1
  | .cl => match operand with | .reg _ => .register_CL | .mem _ => .memory_CL

private def repeatPrefix : RawPrefixes → Option RepeatKind
  | [] => none
  | .repeat kind :: _ => some kind
  | _ :: rest => repeatPrefix rest

/-- The actual decoded typed instruction supplies operand shape and width;
the opcode is taken from the same raw-byte parse. It retains distinctions
which the semantic IR alone erases. No caller selects a numeric base row. -/
private def classify (opcode : Nat) (raw : RawPrefixes) :
    Instruction → Except LookupError (Family × Form)
  | .alu operation _ destination source => do
      let form ← binaryForm destination source (decide (opcode < 64 ∧ 4 ≤ opcode % 8))
      return (aluFamily operation, form)
  | .test _ left right => do
      let form ← binaryForm left right (decide (opcode = 168 ∨ opcode = 169))
      -- TEST's AND is symmetric. Its ModR/M memory,register spelling is the
      -- same table read-only register,memory timing form, not a memory write.
      return (.TEST, if form = .memory_register then .register_memory else form)
  | .mov _ destination source =>
      if 160 ≤ opcode ∧ opcode ≤ 163 then
        .ok (.MOV, if opcode < 162 then .accumulator_memory_moffs else .memory_accumulator_moffs)
      else match destination, source with
        | .reg _, .immediate _ =>
            if opcode = 198 ∨ opcode = 199 then
              .error (.unresolved "C6/C7 generic register-immediate MOV has no distinct byte-count/timing row")
            else .ok (.MOV, .register_immediate)
        | _, _ => do
            let form ← binaryForm destination source false
            return (.MOV, form)
  | .movFromSegment destination _ =>
      .ok (.MOV, match destination with | .reg _ => .reg16_seg_reg | .mem _ => .memory_seg_reg)
  | .movToSegment _ source =>
      .ok (.MOV, match source with | .reg _ => .seg_reg_reg16 | .mem _ => .seg_reg_mem16)
  | .xchg _ left right =>
      if opcode = 144 then .ok (.NOP, .no_operands)
      else if 145 ≤ opcode ∧ opcode ≤ 151 then .ok (.XCHG, .accumulator_reg16_short_encoding)
      else match left, right with
        | .reg _, .reg _ => .ok (.XCHG, .register_register_modrm)
        | .reg _, .mem _ | .mem _, .reg _ => .ok (.XCHG, .memory_register)
        | .mem _, .mem _ => .error (.unresolved "XCHG memory-memory form has no encoding")
  | .push source =>
      match source with
      | .reg _ => if opcode = 255 then
          .error (.unresolved "FF/6 generic register PUSH has no distinct Table2-21 source row")
        else .ok (.PUSH, .register)
      | .mem _ => .ok (.PUSH, .memory)
  | .pop destination =>
      match destination with
      | .reg _ => if opcode = 143 then
          .error (.unresolved "8F/0 generic register POP has no distinct Table2-21 source row")
        else .ok (.POP, .register)
      | .mem _ => .ok (.POP, .memory)
  | .pushSegment _ => .ok (.PUSH, .seg_reg_CS_legal)
  | .popSegment _ => .ok (.POP, .seg_reg_CS_illegal)
  | .lea _ _ => .ok (.LEA, .reg16_mem16)
  | .lds _ _ => .ok (.LDS, .reg16_mem32)
  | .les _ _ => .ok (.LES, .reg16_mem32)
  | .input _ port => .ok (.IN, match port with
      | .immediate _ => .accumulator_immed8 | .dx => .accumulator_DX)
  | .output _ port => .ok (.OUT, match port with
      | .immediate _ => .immed8_accumulator | .dx => .DX_accumulator)
  | .xlat => .ok (.XLAT, .source_table)
  | .unary operation width operand =>
      match operation with
      | .inc | .dec =>
          let family := if operation = .inc then Family.INC else Family.DEC
          match width, operand with
          | .word, .reg _ => if opcode = 255 then
              .error (.unresolved "FF/0,1 generic word-register INC/DEC is not the one-byte short row")
            else .ok (family, .reg16)
          | .byte, .reg _ => .ok (family, .reg8)
          | _, .mem _ => .ok (family, .memory)
      | .neg => .ok (.NEG, memoryOrRegister operand)
      | .not => .ok (.NOT, memoryOrRegister operand)
  | .adjust operation => .ok (adjustFamily operation, .no_operands)
  | .multiplyDivide operation width operand => .ok (multiplyFamily operation, widthOperandForm width operand)
  | .shiftRotate operation _ operand count => .ok (shiftFamily operation, shiftForm operand count)
  | .string operation _ =>
      match repeatPrefix raw with
      | none => .ok (stringFamily operation, .string)
      | some .f3 => .ok (stringFamily operation, .repeat_string)
      | some .f2 => match operation with
          | .cmps | .scas => .ok (stringFamily operation, .repeat_string)
          | _ => .error (.unresolved "F2 repeat on non-comparing strings has no selected Table2-21 source binding")
  | .callNear target => .ok (.CALL, match target with
      | .relative _ => .near_proc
      | .indirect (.reg _) => .regptr16
      | .indirect (.mem _) => .memptr16)
  | .callFar target => .ok (.CALL, match target with
      | .immediate _ _ => .far_proc | .indirect _ => .memptr32)
  | .jumpNear target => .ok (.JMP, match target with
      | .relative _ => if opcode = 235 then .short_label else .near_label
      | .indirect (.reg _) => .regptr16
      | .indirect (.mem _) => .memptr16)
  | .jumpFar target => .ok (.JMP, match target with
      | .immediate _ _ => .far_label | .indirect _ => .memptr32)
  | .returnNear _ => .ok (.RET, if opcode = 194 then .intra_segment_pop else .intra_segment_no_pop)
  | .returnFar _ => .ok (.RET, if opcode = 202 then .inter_segment_pop else .inter_segment_no_pop)
  | .conditionalJump condition _ => .ok (conditionFamily condition, .short_label)
  | .loop condition _ => .ok (loopFamily condition, .short_label)
  | .interrupt vector => if opcode = 204 then .ok (.INT, .immed8_type_3_short_opcode)
      else if vector = 3 then
        .error (.unresolved "CD03 long INT3 cannot use CC one-byte type3 timing row; independent source binding required")
      else .ok (.INT, .immed8_type_3_long_opcode)
  | .into => .ok (.INTO, .no_operands)
  | .iret => .ok (.IRET, .no_operands)
  | .flags operation => .ok (flagFamily operation, .no_operands)
  | .halt => .ok (.HLT, .no_operands)
  | .wait => .ok (.WAIT, .no_operands)
  | .escape _ operand => .ok (.ESC, match operand with
      | .memory _ => .immediate_memory | .registerCode _ => .immediate_register)

/-- Prefix rows are separate source metadata. This does not automatically
sum REP2 with repeated-string setup9 or charge segment override twice. -/
def lookupPrefix : RawPrefix → Except LookupError ReferenceRow
  | .segment _ => checkedReference .SEGMENT .no_operands
  | .lock => checkedReference .LOCK .no_operands
  | .repeat .f3 => checkedReference .REP .no_operands
  | .repeat .f2 => checkedReference .REPNE_REPNZ .no_operands

/-- External timing classes are actual cause types, not invented ISA
instructions. Internal causes require the actual generating encoded form. -/
def lookupExternal : InterruptControl.Cause → Except LookupError ReferenceRow
  | .nonMaskable => checkedReference .NMI .no_operands
  | .maskable _ => checkedReference .INTR .no_operands
  | .singleStep => checkedReference .SINGLE_STEP .no_operands
  | .internal _ => .error (.unresolved "internal interrupt timing needs its actual generating encoded instruction")

/-- Reported source lookup retains documentary conflicts in ReferenceRow.
It is not a timing/flags correctness certificate. It accepts actualbytes only,
not arbitrary caller Decoded/RowId/Form/base-cost inputs. -/
def lookupReported (input : List Byte) : Except LookupError ClassifiedRow := do
  let decoded ← match SectorLisp.Intel8086.decode input with
    | .ok value => .ok value
    | .error error => .error (.decodeFailed error)
  let (raw, body) := Decode.prefixes input.length [] input
  let opcode ← match body.head? with
    | some value => .ok value
    | none => .error (.unresolved "decoded body has no opcode")
  if assessPrefixes raw = .repeatedClass then
    throw (.unresolved "repeated same-class prefixes lack a source timing composition rule")
  let hasRepeat := raw.any (fun rawPrefix => match rawPrefix with
    | .repeat _ => true | _ => false)
  let isString := match decoded.instruction with
    | .string _ _ => true | _ => false
  if hasRepeat && !isString then
    throw (.unresolved "repeat prefix on a non-string instruction lacks source timing binding")
  let (family, form) ← classify opcode.toNat raw decoded.instruction
  let row ← checkedReference family form
  let prefixRows ← raw.mapM lookupPrefix
  return ⟨decoded, opcode, row, prefixRows⟩

/-- Strict lookup refuses source conflicts. Clients needing a named authority
policy must keep the rejected row and both readings, never call it verified. -/
def lookup (input : List Byte) : Except LookupError ClassifiedRow := do
  let classified ← lookupReported input
  if classified.row.conflicts.isEmpty &&
      classified.prefixRows.all (fun row => row.conflicts.isEmpty) then return classified
  else throw (.documentaryConflict classified.row)

end SectorLisp.Intel8086.TimingRows
