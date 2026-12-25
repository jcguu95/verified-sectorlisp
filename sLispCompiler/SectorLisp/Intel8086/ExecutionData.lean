import SectorLisp.Intel8086.Decode
import SectorLisp.Intel8086.PrefetchBus
import SectorLisp.Intel8086.Retirement
import SectorLisp.Intel8086.TransferBus
import SectorLisp.Intel8086.ArithmeticBus
import SectorLisp.Intel8086.StackBus
import SectorLisp.Intel8086.CallBus
import SectorLisp.Intel8086.ReturnBus
import SectorLisp.Intel8086.JumpBus
import SectorLisp.Intel8086.PortBus
import SectorLisp.Intel8086.EscapeBus
import SectorLisp.Intel8086.FlagBus
import SectorLisp.Intel8086.ShiftRotateBus
import SectorLisp.Intel8086.DecimalSignAdapter
import SectorLisp.Intel8086.MultiplyDivideBus
import SectorLisp.Intel8086.IretBus
import SectorLisp.Intel8086.StringBus
import SectorLisp.Intel8086.BusControl

namespace SectorLisp.Intel8086
namespace ExecutionData

/-- Only explicitly named documentary choices are supplied here. They do
not select a target CPU state or guarantee successful device transactions. -/
structure Profiles where
  popSp : StackBus.PopSpPolicy
  shiftZero : ShiftRotateBus.ZeroCountProfile
  decimal : DecimalSignAdapter.SourceProfile
  trapSampling : Retirement.TrapSampling

inductive ContextIssue where
  | repeatedClassUnspecified | requiresRepeatController

def selectedSegment : RawPrefixes → Option Segment
  | [] => none
  | .segment segment :: _ => some segment
  | _ :: rest => selectedSegment rest

/-- A repeated class is an unresolved source context, not a CPU fault.
REP uses its primitive controller. The completed data layer cannot silently
ignore it or accept a caller-chosen segment override. -/
def completedContext (raw : RawPrefixes) : Except ContextIssue (Option Segment) :=
  if raw.any (fun item => match item with | .repeat _ => true | _ => false) then
    .error .requiresRepeatController
  else if assessPrefixes raw = .repeatedClass then
    .error .repeatedClassUnspecified
  else .ok (selectedSegment raw)

def hasLock (raw : RawPrefixes) : Bool :=
  raw.any (fun item => match item with | .lock => true | _ => false)

/-- Prefix LOCK activates the instruction's ownership interlock. There is
no invented implicit XCHG lock. Existing interlock state is retained; the
physical per-beat controller still must gate every data bus transaction. -/
def beginInstruction (consumed : Machine) (raw : RawPrefixes) : Machine :=
  { consumed with locked := consumed.locked || hasLock raw }

def advance (before after : ArchitecturalState) (length : Nat) : ArchitecturalState :=
  SectorLisp.X86.setIp after (ControlFlow.nextIP before length)

/-- A compositional instruction data layer, not an atomic clock-level CPU
step. Every bus effect is a concrete family action over the same actual
world. Sequential IP uses the decoded length including prefixes. CALL/JMP,
RET and conditional branches retain the IP produced by their own semantics.
REP primitives, WAIT and exception entry have separate controller phases
and are deliberately not treated as completed identity instructions here.
This new composition is SOURCE_ONLY pending remote host elaboration and integration. -/
inductive Action {World : Type} (platform : OperandBus.Platform World)
    (profiles : Profiles) (selected : Option Segment) (length : Nat) :
    Instruction → ArchitecturalState → World → List BusAccess.Beat →
      ArchitecturalState → World → Prop where
  | transfer (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : TransferBus.Action platform selected instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | arithmetic (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : ArithmeticBus.Action platform selected instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | push (source : Operand .word) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : StackBus.PushOperand platform selected before world source beats after finalWorld) :
      Action platform profiles selected length (.push source) before world beats
        (advance before after length) finalWorld
  | pop (destination : Operand .word) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : StackBus.PopOperand platform selected profiles.popSp
        before world destination beats after finalWorld) :
      Action platform profiles selected length (.pop destination) before world beats
        (advance before after length) finalWorld
  | pushSegment (source : Segment) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : StackBus.PushSegment platform before world source beats after finalWorld) :
      Action platform profiles selected length (.pushSegment source) before world beats
        (advance before after length) finalWorld
  | popSegment (destination : Segment) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : StackBus.PopSegment platform before world destination beats after finalWorld) :
      Action platform profiles selected length (.popSegment destination) before world beats
        (advance before after length) finalWorld
  | call (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : CallBus.Action platform selected (ControlFlow.nextIP before length)
        instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats after finalWorld
  | returnFromCall (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : ReturnBus.Action platform instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats after finalWorld
  | jump (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : JumpBus.Action platform selected (ControlFlow.nextIP before length)
        instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats after finalWorld
  | port (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : PortBus.Action platform instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | escape (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : EscapeBus.Action platform selected instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | flags (operation : FlagOperation) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : FlagBus.Action platform operation before world beats after finalWorld) :
      Action platform profiles selected length (.flags operation) before world beats
        (advance before after length) finalWorld
  | shift (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : ShiftRotateBus.Action platform selected profiles.shiftZero
        instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | adjust (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : DecimalSignAdapter.Action profiles.decimal
        instruction before world beats after finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | multiplyDivideCompleted (instruction : Instruction) (before after : ArchitecturalState)
      (world finalWorld : World) (beats : List BusAccess.Beat)
      (data : MultiplyDivideBus.Action platform selected instruction before world beats
        (.completed after) finalWorld) :
      Action platform profiles selected length instruction before world beats
        (advance before after length) finalWorld
  | iret (before after : ArchitecturalState) (world finalWorld : World)
      (beats : List BusAccess.Beat)
      (data : IretBus.Return platform before world beats after finalWorld) :
      Action platform profiles selected length .iret before world beats after finalWorld
  | stringSingle (operation : StringOperation) (width : Width)
      (before after : ArchitecturalState) (world finalWorld : World)
      (beats : List BusAccess.Beat)
      (data : StringBus.Iteration platform selected operation width
        before world beats after finalWorld) :
      Action platform profiles selected length (.string operation width) before world beats
        (advance before after length) finalWorld
  | conditional (condition : Condition) (displacement : Byte)
      (before : ArchitecturalState) (world : World) :
      Action platform profiles selected length (.conditionalJump condition displacement)
        before world [] (ControlFlow.conditionalData before condition displacement length) world
  | loop (condition : LoopCondition) (displacement : Byte)
      (before : ArchitecturalState) (world : World) :
      Action platform profiles selected length (.loop condition displacement)
        before world [] (ControlFlow.loopData before condition displacement length) world
  | softwareInterrupt (vector : Byte) (before : ArchitecturalState) (world : World) :
      Action platform profiles selected length (.interrupt vector) before world []
        (advance before before length) world
  | into (before : ArchitecturalState) (world : World) :
      Action platform profiles selected length .into before world []
        (advance before before length) world
  | halt (before : ArchitecturalState) (world : World) :
      Action platform profiles selected length .halt before world []
        (advance before before length) world

/-- Actual parse of exactly the bytes consumed from the queue. A nonempty
remaining suffix must stay in the queue; it cannot be consumed then silently
put back. General incremental decoding/undocumented inputs need distinct
controller states, not a successful-parse premise for every byte stream. -/
structure Parsed {World : Type} (platform : OperandBus.Platform World)
    (before consumed : Machine) (world readWorld : World) where
  events : List PrefetchBus.Event
  bytes : List Byte
  decoded : Decoded
  read : PrefetchBus.ReadBytes platform true before world events bytes consumed readWorld
  actualParse : decode bytes = .ok decoded
  exhausted : decoded.remaining = []

/-- No arbitrary post-machine is accepted as an executed instruction.
The constructor ties the actual typed action to the actual parsed instruction
and world, derives the segment from actual raw prefixes, retains the consumed
queue, then applies retirement. Prefix-context manual correspondence,
per-beat input sampling, arbitration and the remaining
instruction/controller phases are explicit outstanding integration work. -/
inductive Complete {World : Type} (platform : OperandBus.Platform World)
    (profiles : Profiles) :
    Machine → World → List PrefetchBus.Event → List BusAccess.Beat →
      Machine → World → Prop where
  | execute (before consumed : Machine) (world readWorld finalWorld : World)
      (parsed : Parsed platform before consumed world readWorld)
      (selected : Option Segment)
      (context : completedContext parsed.decoded.rawPrefixes = .ok selected)
      (dataArch : ArchitecturalState) (beats : List BusAccess.Beat)
      (execution : Action platform profiles selected parsed.decoded.length
        parsed.decoded.instruction consumed.arch readWorld beats dataArch finalWorld) :
      Complete platform profiles before world parsed.events beats
        (Retirement.finishData parsed.decoded.instruction before
          { beginInstruction consumed parsed.decoded.rawPrefixes with arch := dataArch }
          .completed profiles.trapSampling) finalWorld

theorem prefix_lock_active (consumed : Machine) (raw : RawPrefixes)
    (lockPrefixPresent : hasLock raw = true) :
    (beginInstruction consumed raw).locked = true := by
  simp [beginInstruction, lockPrefixPresent]

theorem prefix_lock_blocks_grant (state : BusControl.State) (raw : RawPrefixes)
    (hold : Bool) (lockPrefixPresent : hasLock raw = true) :
    BusControl.grantDecision
      { state with machine := beginInstruction state.machine raw } hold = none := by
  apply BusControl.locked_no_grant
  exact prefix_lock_active state.machine raw lockPrefixPresent

theorem instruction_begin_preserves_arch (consumed : Machine) (raw : RawPrefixes) :
    (beginInstruction consumed raw).arch = consumed.arch := rfl

theorem advance_preserves_data (before after : ArchitecturalState) (length : Nat) :
    (advance before after length).regs = after.regs ∧
    (advance before after length).segments = after.segments ∧
    (advance before after length).flags = after.flags ∧
    (advance before after length).memory = after.memory := ⟨rfl, rfl, rfl, rfl⟩

theorem advance_uses_decoded_length (before after : ArchitecturalState) (length : Nat) :
    (advance before after length).ip = before.ip + BitVec.ofNat 16 length := rfl

end ExecutionData
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ExecutionData.advance_preserves_data
#print axioms SectorLisp.Intel8086.ExecutionData.advance_uses_decoded_length

#print axioms SectorLisp.Intel8086.ExecutionData.prefix_lock_active
#print axioms SectorLisp.Intel8086.ExecutionData.prefix_lock_blocks_grant
#print axioms SectorLisp.Intel8086.ExecutionData.instruction_begin_preserves_arch
