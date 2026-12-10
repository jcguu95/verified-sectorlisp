import SectorLisp.Intel8086.MemoryIO
import SectorLisp.Intel8086.InterruptEntry

namespace SectorLisp.Intel8086
namespace ControlFlow

/-- Intel1979 Table2-15, printed2-46. Alias mnemonics share these sixteen
encoded conditions; operand signedness belongs to the preceding comparison. -/
def conditionHolds (flags : Flags) : Condition → Bool
  | .o => flags.overflow
  | .no => !flags.overflow
  | .b => flags.carry
  | .ae => !flags.carry
  | .e => flags.zero
  | .ne => !flags.zero
  | .be => flags.carry || flags.zero
  | .a => !(flags.carry || flags.zero)
  | .s => flags.sign
  | .ns => !flags.sign
  | .p => flags.parity
  | .np => !flags.parity
  | .l => flags.sign != flags.overflow
  | .ge => flags.sign == flags.overflow
  | .le => flags.zero || (flags.sign != flags.overflow)
  | .g => !(flags.zero || (flags.sign != flags.overflow))

def signedDisplacement (value : Byte) : Word := BitVec.ofNat 16
  (if value.toNat < 128 then value.toNat else value.toNat + 65280)

def nextIP (st : ArchitecturalState) (length : Nat) : Word :=
  st.ip + BitVec.ofNat 16 length

def branchTaken (st : ArchitecturalState) (condition : Condition) : Bool :=
  conditionHolds st.flags condition

def conditionalData (st : ArchitecturalState) (condition : Condition)
    (displacement : Byte) (length : Nat) : ArchitecturalState :=
  SectorLisp.X86.setIp st (if branchTaken st condition
    then nextIP st length + signedDisplacement displacement else nextIP st length)

def loopTaken (st : ArchitecturalState) : LoopCondition → Bool
  | .cxZero => st.regs .cx == 0
  | .always => st.regs .cx - 1 != 0
  | .e => (st.regs .cx - 1 != 0) && st.flags.zero
  | .ne => (st.regs .cx - 1 != 0) && !st.flags.zero

def loopData (st : ArchitecturalState) (condition : LoopCondition)
    (displacement : Byte) (length : Nat) : ArchitecturalState :=
  let counted := match condition with
    | .cxZero => st
    | _ => SectorLisp.X86.setReg st .cx (st.regs .cx - 1)
  SectorLisp.X86.setIp counted (if loopTaken st condition
    then nextIP st length + signedDisplacement displacement else nextIP st length)

/-- These are ordinary-RAM stack/data kernels. resolvedTarget is the actual
decoded immediate/register/bus-read operand, not a Lisp result or expected
final state. The full platform relation must bind operand reads and stack bus
writes via OperandBus; it must also account for queue reinitialization. -/
def callNearData (st : ArchitecturalState) (resolvedTarget returnOffset : Word) :
    ArchitecturalState :=
  SectorLisp.X86.setIp (InterruptEntry.pushWord st returnOffset) resolvedTarget

def withCodeSegment (st : ArchitecturalState) (segment : Word) : ArchitecturalState :=
  { st with segments := fun name => if name = .cs then segment else st.segments name }

def callFarData (st : ArchitecturalState) (resolvedOffset resolvedSegment returnOffset : Word) :
    ArchitecturalState :=
  let pushedCS := InterruptEntry.pushWord st (st.segments .cs)
  let changedCS := withCodeSegment pushedCS resolvedSegment
  let pushedIP := InterruptEntry.pushWord changedCS returnOffset
  SectorLisp.X86.setIp pushedIP resolvedOffset

def jumpFarData (st : ArchitecturalState) (resolvedOffset resolvedSegment : Word) :
    ArchitecturalState := SectorLisp.X86.setIp (withCodeSegment st resolvedSegment) resolvedOffset

def returnNearData (st : ArchitecturalState) (resolvedOffset adjustment : Word) :
    ArchitecturalState :=
  SectorLisp.X86.setIp (SectorLisp.X86.setReg st .sp (st.regs .sp + 2 + adjustment)) resolvedOffset

def returnFarData (st : ArchitecturalState) (resolvedOffset resolvedSegment adjustment : Word) :
    ArchitecturalState :=
  let advanced := SectorLisp.X86.setReg st .sp (st.regs .sp + 4 + adjustment)
  SectorLisp.X86.setIp (withCodeSegment advanced resolvedSegment) resolvedOffset

def ramReturnNear (st : ArchitecturalState) (adjustment : Word) : ArchitecturalState :=
  returnNearData st (SectorLisp.X86.loadWord st .ss (st.regs .sp)) adjustment

def ramReturnFar (st : ArchitecturalState) (adjustment : Word) : ArchitecturalState :=
  returnFarData st (SectorLisp.X86.loadWord st .ss (st.regs .sp))
    (SectorLisp.X86.loadWord st .ss (st.regs .sp + 2)) adjustment

theorem conditional_flags (st : ArchitecturalState) (condition : Condition)
    (displacement : Byte) (length : Nat) :
    (conditionalData st condition displacement length).flags = st.flags := rfl

theorem conditional_registers (st : ArchitecturalState) (condition : Condition)
    (displacement : Byte) (length : Nat) :
    (conditionalData st condition displacement length).regs = st.regs := rfl

theorem loop_flags (st : ArchitecturalState) (condition : LoopCondition)
    (displacement : Byte) (length : Nat) :
    (loopData st condition displacement length).flags = st.flags := by
  cases condition <;> rfl

theorem jcxz_preserves_count (st : ArchitecturalState) (displacement : Byte) (length : Nat) :
    (loopData st .cxZero displacement length).regs .cx = st.regs .cx := rfl

theorem loop_decrements_count (st : ArchitecturalState) (displacement : Byte) (length : Nat) :
    (loopData st .always displacement length).regs .cx = st.regs .cx - 1 := rfl

theorem near_call_stack (st : ArchitecturalState) (target returnOffset : Word) :
    (callNearData st target returnOffset).regs .sp = st.regs .sp - 2 := rfl

theorem far_call_stack (st : ArchitecturalState) (offset segment returnOffset : Word) :
    (callFarData st offset segment returnOffset).regs .sp = (st.regs .sp - 2) - 2 := rfl

theorem near_call_flags (st : ArchitecturalState) (target returnOffset : Word) :
    (callNearData st target returnOffset).flags = st.flags := rfl

theorem far_call_flags (st : ArchitecturalState) (offset segment returnOffset : Word) :
    (callFarData st offset segment returnOffset).flags = st.flags := rfl

theorem near_return_stack (st : ArchitecturalState) (offset adjustment : Word) :
    (returnNearData st offset adjustment).regs .sp = st.regs .sp + 2 + adjustment := rfl

theorem far_return_stack (st : ArchitecturalState) (offset segment adjustment : Word) :
    (returnFarData st offset segment adjustment).regs .sp = st.regs .sp + 4 + adjustment := rfl

theorem far_jump_memory (st : ArchitecturalState) (offset segment : Word) :
    (jumpFarData st offset segment).memory = st.memory := rfl

end ControlFlow
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ControlFlow.conditional_flags
#print axioms SectorLisp.Intel8086.ControlFlow.conditional_registers
#print axioms SectorLisp.Intel8086.ControlFlow.loop_flags
#print axioms SectorLisp.Intel8086.ControlFlow.jcxz_preserves_count
#print axioms SectorLisp.Intel8086.ControlFlow.loop_decrements_count
#print axioms SectorLisp.Intel8086.ControlFlow.near_call_stack
#print axioms SectorLisp.Intel8086.ControlFlow.far_call_stack
#print axioms SectorLisp.Intel8086.ControlFlow.near_call_flags
#print axioms SectorLisp.Intel8086.ControlFlow.far_call_flags
#print axioms SectorLisp.Intel8086.ControlFlow.near_return_stack
#print axioms SectorLisp.Intel8086.ControlFlow.far_return_stack
#print axioms SectorLisp.Intel8086.ControlFlow.far_jump_memory
