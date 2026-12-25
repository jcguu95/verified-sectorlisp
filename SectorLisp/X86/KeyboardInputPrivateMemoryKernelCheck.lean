import SectorLisp.X86.KeyboardBootFrameKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardInputPrivateMemory
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPushPopDraft
open FirmwareKeyboardSaveCursorDraft FirmwareKeyboardLodswDraft FirmwareKeyboardInputSegment
open FirmwareKeyboardPrivateDsAfterKey FirmwareKeyboardInputReadPipeline

private theorem append_steps {n k : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps k middle out) :
    ArchitectureCore.Steps (n+k) before out := by
  induction first with
  | zero before => simpa using second
  | succ step tail ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih second)

/-- Actual six-step input load and private-DS restoration, before the two
cursor/key stores. Both key and cursor come from real post-segment-load RAM;
no BIOS queue key, service or completed handler is assumed. -/
theorem private_input_memory_exists {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0)
    (entry : before.ip=12) (forward : before.flags.direction=false) :
    ∃ out, ArchitectureCore.Steps 6 before out ∧ out.ip=20 ∧ HandlerCodeLoaded out.memory ∧
      out.segments .cs=keyboardSegment ∧ out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment ∧
      out.regs .sp=before.regs .sp ∧
      out.regs .ax=read16 (popSegment before).memory (physical inputSegment ((popSegment before).regs .si)) ∧
      out.regs .si=(popSegment before).regs .si+2 ∧
      read16 out.memory (physical keyboardSegment 258)=read16 before.memory (physical keyboardSegment 258) ∧
      out.memory=write16 (write16 before.memory (physical 0x7c0 (before.regs .sp-2)) inputSegment)
        (physical 0x7c0 (before.regs .sp-2)) keyboardSegment := by
  have segment:=input_segment_actual (before:=before) loaded cs ss entry
  have segmentCs : (popSegment before).segments .cs=keyboardSegment :=
    (segment.2.2.2.2.1 .cs (by decide)).trans cs
  have segmentSs : (popSegment before).segments .ss=0x7c0 :=
    (segment.2.2.2.2.1 .ss (by decide)).trans ss
  have segmentForward : (popSegment before).flags.direction=false := by
    rw [segment.2.2.2.2.2.2.2.1];exact forward
  have key:=key_load_actual (before:=popSegment before) segment.2.2.1 segmentCs segment.2.2.2.1
    segmentForward segment.2.1 false
  have keyCs : (loadedKey before).segments .cs=keyboardSegment :=
    (congrFun key.segments .cs).trans segmentCs
  have keySs : (loadedKey before).segments .ss=0x7c0 :=
    (congrFun key.segments .ss).trans segmentSs
  have restored:=private_ds_after_key_actual (before:=loadedKey before) key.code keyCs keySs key.entry false false
  have code:=restored.code
  have outCs : (privateKey before).segments .cs=keyboardSegment :=
    (restored.segments .cs (by decide)).trans keyCs
  have outSs : (privateKey before).segments .ss=0x7c0 :=
    (restored.segments .ss (by decide)).trans keySs
  have run4 : ArchitectureCore.Steps 4 before (loadedKey before) :=
    append_steps segment.1 (.succ key.cpu (.zero _))
  refine ⟨_,append_steps run4 restored.cpu,restored.entry,code,outCs,outSs,restored.ds,?_,?_,?_,?_,?_⟩
  · exact (congrFun restored.registers .sp).trans (key.stack.trans segment.2.2.2.2.2.1)
  · exact (congrFun restored.registers .ax).trans key.value
  · exact (congrFun restored.registers .si).trans key.cursor

  · exact FirmwareKeyboardInputSavedRam.private_saved before ss cs

  · exact FirmwareKeyboardBootFrame.input_memory before ss cs

end SectorLisp.X86.FirmwareKeyboardInputPrivateMemory
#print axioms SectorLisp.X86.FirmwareKeyboardInputPrivateMemory.private_input_memory_exists
