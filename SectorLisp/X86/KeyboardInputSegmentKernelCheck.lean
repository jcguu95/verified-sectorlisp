import SectorLisp.X86.KeyboardPrivateDsAfterKeyKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardInputSegment
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPushPopDraft
open FirmwareKeyboardSaveCursorDraft

def loadSegment (before : State) : State :=
  RuntimeCore.execute false (.moveWordImmediate .ax inputSegment) 3 before

def pushSegment (before : State) : State := execute (.push (.reg .ax)) 1 (loadSegment before)

def popSegment (before : State) : State := RuntimeCore.execute false (.popSegment .ds) 1 (pushSegment before)

/-- Three actual decoded instructions load the input-array segment into DS.
The stack store is actual RAM; no desired key or service execution is assumed. -/
theorem input_segment_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0)
    (entry : before.ip=12) :
    ArchitectureCore.Steps 3 before (popSegment before) ∧ (popSegment before).ip=17 ∧
    HandlerCodeLoaded (popSegment before).memory ∧
    (popSegment before).segments .ds=inputSegment ∧
    (∀ segment, segment≠.ds → (popSegment before).segments segment=before.segments segment) ∧
    (popSegment before).regs .sp=before.regs .sp ∧
    (popSegment before).regs .ax=inputSegment ∧
    (popSegment before).flags=before.flags ∧
    (popSegment before).memory=write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-2)) inputSegment := by
  have first : ArchitectureCore.Step before (loadSegment before) := by
    refine ⟨siteInstruction .load_input_segment,3,handler_site_decode loaded cs .load_input_segment entry,?_⟩
    exact ArchitectureCore.Action.base false (.moveWordImmediate .ax inputSegment) 3 before
  have firstCode : HandlerCodeLoaded (loadSegment before).memory := loaded
  have firstCs : (loadSegment before).segments .cs=keyboardSegment := cs
  have firstIp : (loadSegment before).ip=15 := by
    change before.ip+3=15;rw [entry];rfl
  have second : ArchitectureCore.Step (loadSegment before) (pushSegment before) := by
    refine ⟨siteInstruction .push_input_segment,1,handler_site_decode firstCode firstCs .push_input_segment firstIp,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core (.push (.reg .ax))))) 1 (loadSegment before)
  have secondCode : HandlerCodeLoaded (pushSegment before).memory := by
    change HandlerCodeLoaded (write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-2)) inputSegment)
    rw [ss];exact handler_loaded_boot_word loaded _ _
  have secondCs : (pushSegment before).segments .cs=keyboardSegment := cs
  have secondIp : (pushSegment before).ip=16 := by
    change (loadSegment before).ip+1=16;rw [firstIp];rfl
  have third : ArchitectureCore.Step (pushSegment before) (popSegment before) := by
    refine ⟨siteInstruction .pop_input_ds,1,handler_site_decode secondCode secondCs .pop_input_ds secondIp,?_⟩
    exact ArchitectureCore.Action.base false (.popSegment .ds) 1 (pushSegment before)
  refine ⟨.succ first (.succ second (.succ third (.zero _))),?_,secondCode,?_,?_,?_,rfl,rfl,rfl⟩
  · change (pushSegment before).ip+1=17;rw [secondIp];rfl
  · change read16 (write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-2)) inputSegment)
      (physical (before.segments .ss) (before.regs .sp-2))=inputSegment
    exact write16_at _ _ _
  · intro segment different
    change (if segment=.ds then _ else before.segments segment)=before.segments segment
    exact if_neg different
  · change (before.regs .sp-2)+2=before.regs .sp
    exact BitVec.sub_add_cancel _ _

end SectorLisp.X86.FirmwareKeyboardInputSegment
#print axioms SectorLisp.X86.FirmwareKeyboardInputSegment.input_segment_actual
