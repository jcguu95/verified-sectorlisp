import SectorLisp.Intel8086.Operand

/-!
Documented instruction families, Intel 1979 Tables 4-12/4-13.
Aliases share one semantic operation. ESC denotes the six-bit external
operation field; this is not a model of a particular coprocessor.
-/
namespace SectorLisp.Intel8086

inductive AluOperation where
  | add | «or» | adc | sbb | «and» | sub | xor | cmp
  deriving DecidableEq, Repr

inductive UnaryOperation where
  | inc | dec | neg | «not»
  deriving DecidableEq, Repr

inductive ShiftRotateOperation where
  | rol | ror | rcl | rcr | shl | shr | sar
  deriving DecidableEq, Repr

inductive ShiftCount where
  | one | cl
  deriving DecidableEq, Repr

inductive AdjustOperation where
  | aaa | daa | aas | das | aam | aad | cbw | cwd
  deriving DecidableEq, Repr

inductive MultiplyDivideOperation where
  | mul | imul | div | idiv
  deriving DecidableEq, Repr

inductive StringOperation where
  | movs | cmps | stos | lods | scas
  deriving DecidableEq, Repr

inductive Condition where
  | o | no | b | ae | e | ne | be | a | s | ns | p | np | l | ge | le | g
  deriving DecidableEq, Repr

inductive LoopCondition where
  | ne | e | always | cxZero
  deriving DecidableEq, Repr

inductive FlagOperation where
  | clc | cmc | stc | cld | std | cli | sti | lahf | sahf | pushf | popf
  deriving DecidableEq, Repr

inductive Port where
  | immediate (number : Byte)
  | dx

inductive NearTarget where
  | relative (displacement : Word)
  | indirect (operand : Operand .word)

inductive FarTarget where
  | immediate (offset segment : Word)
  | indirect (address : EA16)

inductive EscapeOperand where
  | memory (address : EA16)
  | registerCode (code : Fin 8)
  deriving DecidableEq, Repr

inductive Instruction where
  | mov (width : Width) (destination : Operand width) (source : Source width)
  | movFromSegment (destination : Operand .word) (source : Segment)
  | movToSegment (destination : Segment) (source : Operand .word)
  | xchg (width : Width) (left right : Operand width)
  | push (source : Operand .word)
  | pop (destination : Operand .word)
  | pushSegment (source : Segment)
  | popSegment (destination : Segment)
  | lea (destination : Reg) (source : EA16)
  | lds (destination : Reg) (source : EA16)
  | les (destination : Reg) (source : EA16)
  | input (width : Width) (port : Port)
  | output (width : Width) (port : Port)
  | xlat
  | alu (operation : AluOperation) (width : Width)
      (destination : Operand width) (source : Source width)
  | test (width : Width) (left : Operand width) (right : Source width)
  | unary (operation : UnaryOperation) (width : Width) (operand : Operand width)
  | adjust (operation : AdjustOperation)
  | multiplyDivide (operation : MultiplyDivideOperation)
      (width : Width) (source : Operand width)
  | shiftRotate (operation : ShiftRotateOperation) (width : Width)
      (operand : Operand width) (count : ShiftCount)
  | string (operation : StringOperation) (width : Width)
  | callNear (target : NearTarget)
  | callFar (target : FarTarget)
  | jumpNear (target : NearTarget)
  | jumpFar (target : FarTarget)
  | returnNear (stackAdjustment : Word)
  | returnFar (stackAdjustment : Word)
  | conditionalJump (condition : Condition) (displacement : Byte)
  | loop (condition : LoopCondition) (displacement : Byte)
  | interrupt (vector : Byte)
  | into
  | iret
  | flags (operation : FlagOperation)
  | halt
  | wait
  | escape (operation : Fin 64) (operand : EscapeOperand)

/- Structural form validity; this does not assert opcode correspondence. -/
def Operand.isMemory {width : Width} : Operand width → Bool
  | .reg _ => false
  | .mem _ => true

def Source.isMemory {width : Width} : Source width → Bool
  | .operand value => value.isMemory
  | .immediate _ => false

def Instruction.formWellFormed : Instruction → Bool
  | .mov _ destination source => !(destination.isMemory && source.isMemory)
  | .alu _ _ destination source => !(destination.isMemory && source.isMemory)
  | .test _ left right => !(left.isMemory && right.isMemory)
  | .xchg _ left right => !(left.isMemory && right.isMemory)
  | .popSegment destination => decide (destination ≠ .cs)
  | _ => true

def Instruction.WellFormed (instruction : Instruction) : Prop :=
  instruction.formWellFormed = true

instance (instruction : Instruction) : Decidable instruction.WellFormed :=
  inferInstanceAs (Decidable (instruction.formWellFormed = true))

structure Decoded where
  rawPrefixes : RawPrefixes
  prefixAssessment : PrefixAssessment
  instruction : Instruction
  formValid : instruction.WellFormed
  length : Nat
  remaining : List Byte

inductive DecodeError where
  | needMore (additionalBytes : Nat)
  | notDocumented (reason : String)
  | invalidForm (reason : String)
  | pendingDocumented (reason : String)
  deriving Repr

abbrev DecodeResult := Except DecodeError Decoded

end SectorLisp.Intel8086

