import SectorLisp.Intel8086.Operand
import SectorLisp.Intel8086.InterruptBus
import SectorLisp.Intel8086.PrefetchQueue

namespace SectorLisp.Intel8086
namespace RepeatRestart

/-- Intel1979 printed2-42: after an interrupted repeated string operation
with a second/third prefix, processing resumes at the immediately preceding
prefix. This is a saved instruction address, not rewritten program bytes.
Cases beyond the documented prefix combination are unresolved model input,
not a newly invented CPU exception or a modern15-byte length limit. -/
inductive Unresolved where
  | notRepeated | repeatedPrefixClass | outsideDocumentedCombination
  deriving DecidableEq, Repr

def isRepeat : RawPrefix → Bool
  | .repeat _ => true
  | _ => false

def savedOffset (instructionStart : Word) (raw : RawPrefixes) : Except Unresolved Word :=
  if !raw.any isRepeat then .error .notRepeated
  else if raw.length = 1 then .ok instructionStart
  else if assessPrefixes raw = .repeatedClass then .error .repeatedPrefixClass
  else if raw.length = 2 ∨ raw.length = 3 then
    .ok (instructionStart + BitVec.ofNat 16 (raw.length - 1))
  else .error .outsideDocumentedCombination

/-- The instruction-family/controller bridge must establish that before is
the actual completed primitive boundary and that this original raw prefix
list was consumed from the instruction queue. Here we only derive the entry
frame and its saved IP from those data; no handler endpoint is supplied. -/
def prepareEntry {World : Type} (before : ArchitecturalState) (world : World)
    (instructionStart : Word) (raw : RawPrefixes) (cause : InterruptControl.Cause) :
    Except Unresolved (InterruptBus.Frame World) :=
  match savedOffset instructionStart raw with
  | .error issue => .error issue
  | .ok offset => .ok (InterruptBus.start before world cause offset)

/-- Actual IRET restores the saved IP. Its retirement then flushes the queue
and refetches from the current world. Additional original prefixes are lost
because their addresses are skipped, not because raw code is edited. -/
def afterReturn (restored : Machine) : Machine := Prefetch.reinitialize restored

theorem single_repeat_restarts_at_start (instructionStart : Word) (kind : RepeatKind) :
    savedOffset instructionStart [.repeat kind] = .ok instructionStart := by
  cases kind <;> rfl

theorem segment_then_repeat_restarts_at_repeat (instructionStart : Word)
    (segment : Segment) (kind : RepeatKind) :
    savedOffset instructionStart [.segment segment, .repeat kind] =
      .ok (instructionStart + 1) := by
  cases segment <;> cases kind <;> rfl

theorem repeat_then_segment_restarts_at_segment (instructionStart : Word)
    (segment : Segment) (kind : RepeatKind) :
    savedOffset instructionStart [.repeat kind, .segment segment] =
      .ok (instructionStart + 1) := by
  cases segment <;> cases kind <;> rfl

theorem three_prefixes_restarts_at_last (instructionStart : Word)
    (segment : Segment) (kind : RepeatKind) :
    savedOffset instructionStart [.lock, .repeat kind, .segment segment] =
      .ok (instructionStart + 2) := by
  cases segment <;> cases kind <;> rfl

theorem prepare_entry_saves_derived_offset {World : Type}
    (before : ArchitecturalState) (world : World) (instructionStart offset : Word)
    (raw : RawPrefixes) (cause : InterruptControl.Cause)
    (resolved : savedOffset instructionStart raw = .ok offset) :
    prepareEntry before world instructionStart raw cause =
      .ok (InterruptBus.start before world cause offset) := by
  simp [prepareEntry, resolved]

theorem return_refetches_saved_ip (restored : Machine) :
    (afterReturn restored).prefetch.bytes = [] ∧
    (afterReturn restored).prefetch.nextOffset = restored.arch.ip := ⟨rfl, rfl⟩

theorem return_does_not_rewrite_memory (restored : Machine) :
    (afterReturn restored).arch.memory = restored.arch.memory := rfl

end RepeatRestart
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RepeatRestart.single_repeat_restarts_at_start
#print axioms SectorLisp.Intel8086.RepeatRestart.segment_then_repeat_restarts_at_repeat
#print axioms SectorLisp.Intel8086.RepeatRestart.repeat_then_segment_restarts_at_segment
#print axioms SectorLisp.Intel8086.RepeatRestart.three_prefixes_restarts_at_last
#print axioms SectorLisp.Intel8086.RepeatRestart.prepare_entry_saves_derived_offset
#print axioms SectorLisp.Intel8086.RepeatRestart.return_refetches_saved_ip
#print axioms SectorLisp.Intel8086.RepeatRestart.return_does_not_rewrite_memory
