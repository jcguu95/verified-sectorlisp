import SectorLisp.X86.KeyboardInputSegmentKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardInputReadPipeline
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPushPopDraft
open FirmwareKeyboardSaveCursorDraft FirmwareKeyboardLodswDraft FirmwareKeyboardInputSegment
open FirmwareKeyboardPrivateDsAfterKey FirmwareKeyboardCommitKey

def loadedKey (before : State) : State := keyLoadState false (popSegment before)
def privateKey (before : State) : State := popDsState false false (loadedKey before)
def committedKey (before : State) : State := saveKey (privateKey before)

private theorem append_steps {n k : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps k middle out) :
    ArchitectureCore.Steps (n+k) before out := by
  induction first with
  | zero before => simpa using second
  | succ step tail ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih second)

/-- Complete actual IP12-28 input load and cursor/key commit. The key is read
from the real post-segment-load RAM, not supplied as a desired service value.
The full firmware ABI and queue-memory compatibility remain separate duties. -/
theorem input_read_commit_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0)
    (entry : before.ip=12) (forward : before.flags.direction=false) :
    ArchitectureCore.Steps 8 before (committedKey before) ∧ (committedKey before).ip=28 ∧
    HandlerCodeLoaded (committedKey before).memory ∧
    read16 (committedKey before).memory (physical keyboardSegment 260)=
      read16 (popSegment before).memory (physical inputSegment ((popSegment before).regs .si)) ∧
    read16 (committedKey before).memory (physical keyboardSegment 256)=
      (popSegment before).regs .si+2 ∧
    (committedKey before).regs .sp=before.regs .sp := by
  have segment:=input_segment_actual loaded cs ss entry
  have segmentCs : (popSegment before).segments .cs=keyboardSegment :=
    (segment.2.2.2.2.1 .cs (by decide)).trans cs
  have segmentSs : (popSegment before).segments .ss=0x7c0 :=
    (segment.2.2.2.2.1 .ss (by decide)).trans ss
  have segmentForward : (popSegment before).flags.direction=false := by
    rw [segment.2.2.2.2.2.2.2.1];exact forward
  have key:=key_load_actual segment.2.2.1 segmentCs segment.2.2.2.1 segmentForward segment.2.1 false
  have keyCs : (loadedKey before).segments .cs=keyboardSegment :=
    (congrFun key.segments .cs).trans segmentCs
  have keySs : (loadedKey before).segments .ss=0x7c0 :=
    (congrFun key.segments .ss).trans segmentSs
  have privateStep:=private_ds_after_key_actual key.code keyCs keySs key.entry false false
  have privateCs : (privateKey before).segments .cs=keyboardSegment :=
    (privateStep.segments .cs (by decide)).trans keyCs
  have commit:=commit_key_actual privateStep.code privateCs privateStep.ds privateStep.entry
  have run4 : ArchitectureCore.Steps 4 before (loadedKey before) :=
    append_steps segment.1 (.succ key.cpu (.zero _))
  have run6 : ArchitectureCore.Steps 6 before (privateKey before) := append_steps run4 privateStep.cpu
  have keyWord : (privateKey before).regs .ax=
      read16 (popSegment before).memory (physical inputSegment ((popSegment before).regs .si)) := by
    exact (congrFun privateStep.registers .ax).trans key.value
  have cursorWord : (privateKey before).regs .si=(popSegment before).regs .si+2 := by
    exact (congrFun privateStep.registers .si).trans key.cursor
  refine ⟨append_steps run6 commit.1,commit.2.1,commit.2.2.2.2.2.1,?_,?_,?_⟩
  · exact commit.2.2.2.2.2.2.2.trans keyWord
  · exact commit.2.2.2.2.2.2.1.trans cursorWord
  · exact (congrFun commit.2.2.1 .sp).trans ((congrFun privateStep.registers .sp).trans (key.stack.trans segment.2.2.2.2.2.1))

end SectorLisp.X86.FirmwareKeyboardInputReadPipeline
#print axioms SectorLisp.X86.FirmwareKeyboardInputReadPipeline.input_read_commit_actual
