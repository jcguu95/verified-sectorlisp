import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.RegisterTransfer

namespace SectorLisp.Intel8086.StackBus

open BusAccess RegisterTransfer

open OperandBus

def pushTarget (st : ArchitecturalState) : Target :=
  .memory (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp - 2))

def popTarget (st : ArchitecturalState) : Target :=
  .memory (SectorLisp.X86.physical (st.segments .ss) (st.regs .sp))

def afterPush {World : Type} (platform : Platform World) (st : ArchitecturalState)
    (world : World) : ArchitecturalState :=
  {SectorLisp.X86.setReg st .sp (st.regs .sp - 2) with memory := platform.ram world}

def afterPop {World : Type} (platform : Platform World) (st : ArchitecturalState)
    (world : World) : ArchitecturalState :=
  {SectorLisp.X86.setReg st .sp (st.regs .sp + 2) with memory := platform.ram world}

inductive PushWord {World : Type} (platform : Platform World) :
    ArchitecturalState → World → Word → List Beat → ArchitecturalState → World → Prop where
  | bus (st : ArchitecturalState) (before after : World) (value : Word) (beats : List Beat)
      (coherent : st.memory = platform.ram before)
      (write : WriteWord platform.bus before (pushTarget st) value beats after) :
      PushWord platform st before value beats (afterPush platform st after) after

inductive PopWord {World : Type} (platform : Platform World) :
    ArchitecturalState → World → Word → List Beat → ArchitecturalState → World → Prop where
  | bus (st : ArchitecturalState) (before after : World) (value : Word) (beats : List Beat)
      (coherent : st.memory = platform.ram before)
      (read : ReadWord platform.bus before (popTarget st) value beats after) :
      PopWord platform st before value beats (afterPop platform st after) after

/-- The original 8086 PUSH SP stores the decremented SP. Other register
sources retain their original value. This does not use a later x86 old-SP rule. -/
def pushedRegisterValue (st : ArchitecturalState) (source : Reg) : Word :=
  if source = .sp then st.regs .sp - 2 else st.regs source

/-- The manual's POP prose transfers to the destination then increments SP;
the SP-destination corner needs an explicit source-authority policy. Do not
silently select modern increment-before-destination behavior. -/
inductive PopSpPolicy where
  | incrementBeforeDestination
  | incrementAfterDestination

def finishPopRegister (policy : PopSpPolicy) (popped : ArchitecturalState)
    (destination : Reg) (value : Word) : ArchitecturalState :=
  let result := SectorLisp.X86.setReg popped destination value
  match policy with
  | .incrementBeforeDestination => result
  | .incrementAfterDestination =>
      if destination = .sp then SectorLisp.X86.setReg result .sp (value + 2) else result

inductive PushRegister {World : Type} (platform : Platform World) :
    ArchitecturalState → World → Reg → List Beat → ArchitecturalState → World → Prop where
  | apply (st out : ArchitecturalState) (before after : World) (source : Reg) (beats : List Beat)
      (push : PushWord platform st before (pushedRegisterValue st source) beats out after) :
      PushRegister platform st before source beats out after

inductive PopRegister {World : Type} (platform : Platform World)
    (policy : PopSpPolicy) : ArchitecturalState → World → Reg → List Beat →
      ArchitecturalState → World → Prop where
  | apply (st popped : ArchitecturalState) (before after : World) (destination : Reg)
      (value : Word) (beats : List Beat)
      (pop : PopWord platform st before value beats popped after) :
      PopRegister platform policy st before destination beats
        (finishPopRegister policy popped destination value) after

inductive PushSegment {World : Type} (platform : Platform World) :
    ArchitecturalState → World → Segment → List Beat → ArchitecturalState → World → Prop where
  | apply (st out : ArchitecturalState) (before after : World) (source : Segment)
      (beats : List Beat)
      (push : PushWord platform st before (st.segments source) beats out after) :
      PushSegment platform st before source beats out after

/-- POP CS is explicitly illegal in printed2-62; no #UD/modern fault is
invented. Decoding/form validation must reject that unused instruction form.
Other segment loads request the root controller's recognition shadow. -/
inductive PopSegment {World : Type} (platform : Platform World) :
    ArchitecturalState → World → Segment → List Beat → ArchitecturalState → World → Prop where
  | apply (st popped : ArchitecturalState) (before after : World) (destination : Segment)
      (value : Word) (beats : List Beat) (allowed : destination ≠ .cs)
      (pop : PopWord platform st before value beats popped after) :
      PopSegment platform st before destination beats
        (movToSegmentData popped destination value) after

/-- PUSH reads its source with the decremented SP register, but freezes the
ordinary 8086 EA from the original registers (EA16 has no SP base form).
The source bus read precedes the stack write; both update the same World. -/
inductive PushOperand {World : Type} (platform : Platform World)
    (selected : Option Segment) : ArchitecturalState → World → Operand .word →
      List Beat → ArchitecturalState → World → Prop where
  | apply (st out : ArchitecturalState) (before middle after : World)
      (source : Operand .word) (value : Word) (reads writes : List Beat)
      (read : OperandBus.Read platform
        (SectorLisp.X86.setReg st .sp (st.regs .sp - 2))
        (freeze st selected source) value before reads middle)
      (push : PushWord platform (refresh platform st middle) middle value writes out after) :
      PushOperand platform selected st before source (reads ++ writes) out after

/-- POP reads SS:oldSP before writing its destination. The destination EA is
frozen from the original state; SP is not an EA16 base. The policy concerns
only the SP register destination, not a supplied successful endpoint. -/
def finishPopOperand (policy : PopSpPolicy) (destination : Operand .word)
    (written : ArchitecturalState) : ArchitecturalState :=
  match policy, destination with
  | .incrementAfterDestination, .reg .sp =>
      SectorLisp.X86.setReg written .sp (written.regs .sp + 2)
  | _, _ => written

inductive PopOperand {World : Type} (platform : Platform World)
    (selected : Option Segment) (policy : PopSpPolicy) :
    ArchitecturalState → World → Operand .word → List Beat →
      ArchitecturalState → World → Prop where
  | apply (st popped written : ArchitecturalState) (before middle after : World)
      (destination : Operand .word) (value : Word) (reads writes : List Beat)
      (pop : PopWord platform st before value reads popped middle)
      (write : OperandBus.Write platform popped (freeze st selected destination)
        value middle writes written after) :
      PopOperand platform selected policy st before destination (reads ++ writes)
        (finishPopOperand policy destination written) after

theorem pushWord_frame {World : Type} {platform : Platform World}
    {st out : ArchitecturalState} {before after : World} {value : Word} {beats : List Beat}
    (push : PushWord platform st before value beats out after) :
    out.segments = st.segments ∧ out.flags = st.flags ∧ out.ip = st.ip := by
  cases push
  exact ⟨rfl,rfl,rfl⟩

theorem popWord_frame {World : Type} {platform : Platform World}
    {st out : ArchitecturalState} {before after : World} {value : Word} {beats : List Beat}
    (pop : PopWord platform st before value beats out after) :
    out.segments = st.segments ∧ out.flags = st.flags ∧ out.ip = st.ip := by
  cases pop
  exact ⟨rfl,rfl,rfl⟩

end SectorLisp.Intel8086.StackBus

#print axioms SectorLisp.Intel8086.StackBus.pushWord_frame
#print axioms SectorLisp.Intel8086.StackBus.popWord_frame
