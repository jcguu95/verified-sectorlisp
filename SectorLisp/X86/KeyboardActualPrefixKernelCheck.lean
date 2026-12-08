import SectorLisp.X86.KeyboardFirstStepKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardTwoStepDraft

open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardFirstStepDraft FirmwareKeyboardVectorDraft FirmwareKeyboardInterruptEntryDraft

/- UNCOMPILED actual two-INC prefix. The exact uncompiled first-step, vector
and actual-INT-loading providers above are dependencies, not kernel facts. -/

def twoIncState (firstAuxiliary secondAuxiliary : Bool) (entered : State) : State :=
  firstIncState secondAuxiliary (firstIncState firstAuxiliary entered)

theorem two_inc_frame (firstAuxiliary secondAuxiliary : Bool) (entered : State) :
    (twoIncState firstAuxiliary secondAuxiliary entered).memory=entered.memory ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).segments=entered.segments ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).regs .sp=
      entered.regs .sp+BitVec.ofNat 16 2 ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).flags.direction=entered.flags.direction := by
  have first := first_inc_frame firstAuxiliary entered
  have second := first_inc_frame secondAuxiliary (firstIncState firstAuxiliary entered)
  refine ⟨second.1.trans first.1,second.2.1.trans first.2.1,?_,
    second.2.2.2.2.trans first.2.2.2.2⟩
  change (firstIncState secondAuxiliary (firstIncState firstAuxiliary entered)).regs .sp=_
  rw [second.2.2.1,first.2.2.1,BitVec.add_assoc] <;> rfl

theorem handler_two_inc_actual {entered : State}
    (loaded : HandlerCodeLoaded entered.memory) (cs : entered.segments .cs=keyboardSegment)
    (entry : entered.ip=BitVec.ofNat 16 0) (firstAuxiliary secondAuxiliary : Bool) :
    ArchitectureCore.Steps 2 entered (twoIncState firstAuxiliary secondAuxiliary entered) ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).ip=BitVec.ofNat 16 2 ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).regs .sp=
      entered.regs .sp+BitVec.ofNat 16 2 ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).memory=entered.memory ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).segments=entered.segments ∧
    (twoIncState firstAuxiliary secondAuxiliary entered).flags.direction=entered.flags.direction ∧
    HandlerCodeLoaded (twoIncState firstAuxiliary secondAuxiliary entered).memory := by
  let middle := firstIncState firstAuxiliary entered
  have first := handler_first_inc_actual loaded cs entry firstAuxiliary
  have firstFrame := first_inc_frame firstAuxiliary entered
  have middleCode : HandlerCodeLoaded middle.memory := first.2.2.2.2.2.2.2
  have middleCs : middle.segments .cs=keyboardSegment := (congrFun firstFrame.2.1 .cs).trans cs
  have middleIp : middle.ip=BitVec.ofNat 16 1 := first.2.2.1
  have consumed := handler_site_fetch_prefix middleCode middleCs .inc_sp_1 middleIp
  change (fetch middle).take 1=[0x44] at consumed
  have decodedPrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0x44]++suffix)=some (.base (.incWord .sp),1) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := decodedPrefix ((fetch middle).drop 1)
  rw [← consumed,List.take_append_drop] at decoded
  have secondRuntime : RuntimeCore.Step middle (twoIncState firstAuxiliary secondAuxiliary entered) := by
    refine ⟨secondAuxiliary,?_⟩
    change RuntimeCore.stepWithAuxiliary secondAuxiliary middle=some (firstIncState secondAuxiliary middle)
    simp only [RuntimeCore.stepWithAuxiliary,decoded,firstIncState] <;> rfl
  have second := ArchitectureCore.base_step_lift secondRuntime
  have frame := two_inc_frame firstAuxiliary secondAuxiliary entered
  have nextFrame := first_inc_frame secondAuxiliary middle
  have ip : (twoIncState firstAuxiliary secondAuxiliary entered).ip=BitVec.ofNat 16 2 := by
    change (firstIncState secondAuxiliary middle).ip=_
    rw [nextFrame.2.2.2.1,middleIp] <;> rfl
  have code : HandlerCodeLoaded (twoIncState firstAuxiliary secondAuxiliary entered).memory := by
    rw [frame.1]
    exact loaded
  exact ⟨.succ first.2.1 (.succ second (.zero _)),ip,frame.2.2.1,
    frame.1,frame.2.1,frame.2.2.2,code⟩

/-- Original INT layout supplies the natural-SP arithmetic without a new
resource premise. The two body steps begin at the actual entered INT state. -/
theorem keyboard_interrupt_two_inc_actual {before : State} (layout : InterruptLayout before)
    (vector : KeyboardVectorCompatible before.memory) (loaded : HandlerCodeLoaded before.memory)
    (image : Word) (firstAuxiliary secondAuxiliary : Bool) :
    let entered := interruptData before (BitVec.ofNat 8 22) 2 image
    let out := twoIncState firstAuxiliary secondAuxiliary entered
    ArchitectureCore.Steps 2 entered out ∧ (out.regs .sp).toNat=(before.regs .sp).toNat-4 ∧
      out.ip=BitVec.ofNat 16 2 ∧ out.memory=entered.memory ∧ out.segments=entered.segments ∧
      out.flags.direction=entered.flags.direction ∧ HandlerCodeLoaded out.memory := by
  let entered := interruptData before (BitVec.ofNat 8 22) 2 image
  have initial := keyboard_interrupt_loaded_first_decode layout vector loaded image
  have run := handler_two_inc_actual initial.1 initial.2.1 initial.2.2.1 firstAuxiliary secondAuxiliary
  have frame := two_inc_frame firstAuxiliary secondAuxiliary entered
  have enteredNat : (entered.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    change (before.regs .sp-BitVec.ofNat 16 6).toNat=_
    exact word_decrement_toNat (before.regs .sp) 6 (by have lower:=layout.lower; omega)
  have outNat : ((twoIncState firstAuxiliary secondAuxiliary entered).regs .sp).toNat=
      (before.regs .sp).toNat-4 := by
    rw [frame.2.2.1]
    change ((entered.regs .sp).toNat+2)%65536=(before.regs .sp).toNat-4
    rw [enteredNat]
    have lower := layout.lower
    have upper := layout.upper
    omega
  exact ⟨run.1,outNat,run.2.1,frame.1,frame.2.1,frame.2.2.2,run.2.2.2.2.2.2⟩

end SectorLisp.X86.FirmwareKeyboardTwoStepDraft

#print axioms SectorLisp.X86.FirmwareKeyboardTwoStepDraft.two_inc_frame
#print axioms SectorLisp.X86.FirmwareKeyboardTwoStepDraft.handler_two_inc_actual
#print axioms SectorLisp.X86.FirmwareKeyboardTwoStepDraft.keyboard_interrupt_two_inc_actual

namespace SectorLisp.X86.FirmwareKeyboardPushPopDraft

open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardFirstStepDraft
open FirmwareKeyboardInterruptEntryDraft FirmwareKeyboardTwoStepDraft

/- UNCOMPILED actual PUSH CS / POP DS after the two INC steps. All code and
RAM frames come from actual stores/reads; no queue or BIOS completion is input. -/

def pushCsState (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (.pushSegment .cs) 1 before

def popDsState (pushAuxiliary popAuxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute popAuxiliary (.popSegment .ds) 1 (pushCsState pushAuxiliary before)

private theorem word_sub_two_add_two (word : Word) :
    (word-BitVec.ofNat 16 2)+BitVec.ofNat 16 2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound : word.toNat<65536 := word.isLt
  have two : (BitVec.ofNat 16 2).toNat=2 := by decide
  simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
  omega

private theorem word_add_two_sub_two (word : Word) :
    (word+BitVec.ofNat 16 2)-BitVec.ofNat 16 2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound : word.toNat<65536 := word.isLt
  have two : (BitVec.ofNat 16 2).toNat=2 := by decide
  simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
  omega

/-- A boot word's second physical byte can be at97280; it still lies far
below the independently loaded handler at196608. No Word no-wrap is required. -/
theorem handler_loaded_boot_word {memory : Memory} (loaded : HandlerCodeLoaded memory)
    (offset value : Word) : HandlerCodeLoaded (write16 memory (physical 0x7c0 offset) value) := by
  intro index inside
  have point := handler_address_toNat index inside
  have address := physical_boot_toNat offset
  have offsetBound : offset.toNat<65536 := offset.isLt
  have frame : write16 memory (physical 0x7c0 offset) value
      (physical keyboardSegment (BitVec.ofNat 16 index))=
      memory (physical keyboardSegment (BitVec.ofNat 16 index)) := by
    apply write16_interval_frame (lower := 31744) (upper := 97281)
    · rw [address]; omega
    · rw [address]; omega
    · rw [address]; omega
    · exact Or.inr (by rw [point]; omega)
  rw [frame]
  exact loaded index inside

theorem push_cs_readback (auxiliary : Bool) (before : State) :
    loadWord (pushCsState auxiliary before) .ss ((pushCsState auxiliary before).regs .sp)=
      before.segments .cs := by
  change read16 (write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) (before.segments .cs))
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2))=before.segments .cs
  exact write16_at _ _ _

structure PushPopPrivatePost (before out : State) : Prop where
  cpu : ArchitectureCore.Steps 2 before out
  code : HandlerCodeLoaded out.memory
  entry : out.ip=BitVec.ofNat 16 4
  registers : out.regs=before.regs
  segments : ∀ segment, segment≠.ds → out.segments segment=before.segments segment
  ds : out.segments .ds=keyboardSegment
  direction : out.flags.direction=before.flags.direction
  memory : out.memory=write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) keyboardSegment

theorem push_pop_private_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0)
    (entry : before.ip=BitVec.ofNat 16 2) (pushAuxiliary popAuxiliary : Bool) :
    PushPopPrivatePost before (popDsState pushAuxiliary popAuxiliary before) := by
  have consumed := handler_site_fetch_prefix loaded cs .push_cs entry
  change (fetch before).take 1=[0x0e] at consumed
  have decodedPrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0x0e]++suffix)=some (.pushSegment .cs,1) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := decodedPrefix ((fetch before).drop 1)
  rw [← consumed,List.take_append_drop] at decoded
  have push : RuntimeCore.Step before (pushCsState pushAuxiliary before) := by
    refine ⟨pushAuxiliary,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,pushCsState]
  have pushCode : HandlerCodeLoaded (pushCsState pushAuxiliary before).memory := by
    change HandlerCodeLoaded (write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) (before.segments .cs))
    rw [ss]
    exact handler_loaded_boot_word loaded _ _
  have pushCs : (pushCsState pushAuxiliary before).segments .cs=keyboardSegment := cs
  have pushIp : (pushCsState pushAuxiliary before).ip=BitVec.ofNat 16 3 := by
    change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 3
    rw [entry] <;> rfl
  have popConsumed := handler_site_fetch_prefix pushCode pushCs .pop_private_ds pushIp
  change (fetch (pushCsState pushAuxiliary before)).take 1=[0x1f] at popConsumed
  have popPrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0x1f]++suffix)=some (.popSegment .ds,1) := by
    intro suffix
    cases suffix <;> rfl
  have popDecoded := popPrefix ((fetch (pushCsState pushAuxiliary before)).drop 1)
  rw [← popConsumed,List.take_append_drop] at popDecoded
  have pop : RuntimeCore.Step (pushCsState pushAuxiliary before) (popDsState pushAuxiliary popAuxiliary before) := by
    refine ⟨popAuxiliary,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,popDecoded,popDsState]
  have stack : (popDsState pushAuxiliary popAuxiliary before).regs .sp=before.regs .sp := by
    change (before.regs .sp-BitVec.ofNat 16 2)+BitVec.ofNat 16 2=before.regs .sp
    exact word_sub_two_add_two _
  refine ⟨.succ (ArchitectureCore.base_step_lift push)
      (.succ (ArchitectureCore.base_step_lift pop) (.zero _)),?_,?_,?_,?_,?_,rfl,?_⟩
  · change HandlerCodeLoaded (pushCsState pushAuxiliary before).memory
    exact pushCode
  · change (pushCsState pushAuxiliary before).ip+BitVec.ofNat 16 1=BitVec.ofNat 16 4
    rw [pushIp] <;> rfl
  · funext register
    cases register <;> try rfl
    exact stack
  · intro segment different
    change (if segment=.ds then loadWord (pushCsState pushAuxiliary before) .ss
      ((pushCsState pushAuxiliary before).regs .sp) else before.segments segment)=before.segments segment
    exact if_neg different
  · change loadWord (pushCsState pushAuxiliary before) .ss
      ((pushCsState pushAuxiliary before).regs .sp)=keyboardSegment
    exact (push_cs_readback pushAuxiliary before).trans cs
  · change write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-BitVec.ofNat 16 2)) (before.segments .cs)=_
    rw [cs]

private theorem append_steps {firstCount secondCount : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps firstCount before middle)
    (second : ArchitectureCore.Steps secondCount middle out) :
    ArchitectureCore.Steps (firstCount+secondCount) before out := by
  revert second
  induction first with
  | zero before =>
    intro second
    simpa only [Nat.zero_add] using second
  | succ step tail ih =>
    intro second
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih second)

def fourState (firstAuxiliary secondAuxiliary pushAuxiliary popAuxiliary : Bool) (entered : State) : State :=
  popDsState pushAuxiliary popAuxiliary (twoIncState firstAuxiliary secondAuxiliary entered)

/-- The fourth actual prefix state uses only the original INT saved-IP word
as temporary RAM. Saved CS/FLAGS preservation is a separate byte-frame proof. -/
theorem handler_four_actual {entered : State} (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment) (ss : entered.segments .ss=0x7c0)
    (entry : entered.ip=BitVec.ofNat 16 0)
    (firstAuxiliary secondAuxiliary pushAuxiliary popAuxiliary : Bool) :
    let out := fourState firstAuxiliary secondAuxiliary pushAuxiliary popAuxiliary entered
    ArchitectureCore.Steps 4 entered out ∧ out.ip=BitVec.ofNat 16 4 ∧
      out.regs .sp=entered.regs .sp+BitVec.ofNat 16 2 ∧
      out.memory=write16 entered.memory (physical (entered.segments .ss) (entered.regs .sp)) keyboardSegment ∧
      out.segments .ds=keyboardSegment ∧
      (∀ segment, segment≠.ds → out.segments segment=entered.segments segment) ∧
      out.flags.direction=entered.flags.direction ∧ HandlerCodeLoaded out.memory := by
  have first := handler_two_inc_actual loaded cs entry firstAuxiliary secondAuxiliary
  have frame := two_inc_frame firstAuxiliary secondAuxiliary entered
  have middleCs := (congrFun frame.2.1 .cs).trans cs
  have middleSs := (congrFun frame.2.1 .ss).trans ss
  have pair := push_pop_private_actual first.2.2.2.2.2.2 middleCs middleSs first.2.1 pushAuxiliary popAuxiliary
  have memory : (fourState firstAuxiliary secondAuxiliary pushAuxiliary popAuxiliary entered).memory=
      write16 entered.memory (physical (entered.segments .ss) (entered.regs .sp)) keyboardSegment := by
    rw [fourState,pair.memory,frame.1,frame.2.1,frame.2.2.1,word_add_two_sub_two]
  refine ⟨append_steps first.1 pair.cpu,pair.entry,?_,memory,pair.ds,?_,
    pair.direction.trans frame.2.2.2,pair.code⟩
  · exact (congrFun pair.registers .sp).trans frame.2.2.1
  · intro segment different
    exact (pair.segments segment different).trans (congrFun frame.2.1 segment)

end SectorLisp.X86.FirmwareKeyboardPushPopDraft

#print axioms SectorLisp.X86.FirmwareKeyboardPushPopDraft.handler_loaded_boot_word
#print axioms SectorLisp.X86.FirmwareKeyboardPushPopDraft.push_cs_readback
#print axioms SectorLisp.X86.FirmwareKeyboardPushPopDraft.push_pop_private_actual
#print axioms SectorLisp.X86.FirmwareKeyboardPushPopDraft.handler_four_actual


namespace SectorLisp.X86.FirmwareKeyboardSaveCursorDraft

open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardCodeWriteDraft

/- UNCOMPILED two actual instructions at IP4 and IP8. The cursor is obtained
from RAM; no queue value, completed handler or desired endpoint is an input. -/
def privateOperand (offset : Nat) : Operand :=
  .memory (eaOfCode 6 (BitVec.ofNat 16 offset) true)

def saveSiState (before : State) : State :=
  execute (.mov (privateOperand 258) (.reg .si)) 4 before

def loadCursorState (before : State) : State :=
  execute (.mov (.reg .si) (privateOperand 256)) 4 (saveSiState before)

theorem private_cursor_read_frame (memory : Memory) (value : Word) :
    read16 (write16 memory (physical keyboardSegment (BitVec.ofNat 16 258)) value)
      (physical keyboardSegment (BitVec.ofNat 16 256)) =
    read16 memory (physical keyboardSegment (BitVec.ofNat 16 256)) := by
  exact read16_frame (by decide) (by decide) (by decide) (by decide)

theorem save_si_memory (before : State) (ds : before.segments .ds=keyboardSegment) :
    (saveSiState before).memory=write16 before.memory
      (physical keyboardSegment (BitVec.ofNat 16 258)) (before.regs .si) := by
  change write16 before.memory (physical (before.segments .ds) (BitVec.ofNat 16 258))
    (before.regs .si)=_
  rw [ds]

theorem load_cursor_actual_ram (before : State) (ds : before.segments .ds=keyboardSegment) :
    (loadCursorState before).regs .si=
      read16 before.memory (physical keyboardSegment (BitVec.ofNat 16 256)) := by
  change read16 (saveSiState before).memory
    (physical (before.segments .ds) (BitVec.ofNat 16 256))=_
  rw [ds,save_si_memory before ds]
  exact private_cursor_read_frame _ _

theorem saved_si_readback (before : State) (ds : before.segments .ds=keyboardSegment) :
    read16 (loadCursorState before).memory
      (physical keyboardSegment (BitVec.ofNat 16 258))=before.regs .si := by
  change read16 (saveSiState before).memory
    (physical keyboardSegment (BitVec.ofNat 16 258))=_
  rw [save_si_memory before ds]
  exact write16_at _ _ _

structure SaveCursorPost (before out : State) : Prop where
  cpu : ArchitectureCore.Steps 2 before out
  entry : out.ip=BitVec.ofNat 16 12
  cursor : out.regs .si=read16 before.memory (physical keyboardSegment (BitVec.ofNat 16 256))
  registers : ∀ register, register≠.si → out.regs register=before.regs register
  segments : out.segments=before.segments
  flags : out.flags=before.flags
  memory : out.memory=write16 before.memory
    (physical keyboardSegment (BitVec.ofNat 16 258)) (before.regs .si)
  saved : read16 out.memory (physical keyboardSegment (BitVec.ofNat 16 258))=before.regs .si
  code : HandlerCodeLoaded out.memory

theorem save_cursor_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ds : before.segments .ds=keyboardSegment)
    (entry : before.ip=BitVec.ofNat 16 4) : SaveCursorPost before (loadCursorState before) := by
  have decoded := handler_site_decode loaded cs .save_si entry
  have saveStep : ArchitectureCore.Step before (saveSiState before) := by
    refine ⟨siteInstruction .save_si,4,decoded,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core
      (.mov (privateOperand 258) (.reg .si))))) 4 before
  have saveCode : HandlerCodeLoaded (saveSiState before).memory := by
    rw [save_si_memory before ds]
    exact handler_loaded_private_write16 loaded _ _ (by decide)
  have saveCs : (saveSiState before).segments .cs=keyboardSegment := cs
  have saveIp : (saveSiState before).ip=BitVec.ofNat 16 8 := by
    change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 8
    rw [entry] <;> rfl
  have nextDecoded := handler_site_decode saveCode saveCs .load_cursor saveIp
  have loadStep : ArchitectureCore.Step (saveSiState before) (loadCursorState before) := by
    refine ⟨siteInstruction .load_cursor,4,nextDecoded,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core
      (.mov (.reg .si) (privateOperand 256))))) 4 (saveSiState before)
  refine ⟨.succ saveStep (.succ loadStep (.zero _)),?_,load_cursor_actual_ram before ds,
    ?_,rfl,rfl,save_si_memory before ds,saved_si_readback before ds,saveCode⟩
  · change (saveSiState before).ip+BitVec.ofNat 16 4=BitVec.ofNat 16 12
    rw [saveIp] <;> rfl
  · intro register different
    change (if register=.si then _ else before.regs register)=before.regs register
    exact if_neg different

end SectorLisp.X86.FirmwareKeyboardSaveCursorDraft

#print axioms SectorLisp.X86.FirmwareKeyboardSaveCursorDraft.private_cursor_read_frame
#print axioms SectorLisp.X86.FirmwareKeyboardSaveCursorDraft.save_si_memory
#print axioms SectorLisp.X86.FirmwareKeyboardSaveCursorDraft.load_cursor_actual_ram
#print axioms SectorLisp.X86.FirmwareKeyboardSaveCursorDraft.saved_si_readback
#print axioms SectorLisp.X86.FirmwareKeyboardSaveCursorDraft.save_cursor_actual



namespace SectorLisp.X86.FirmwareKeyboardLodswDraft

open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

/- The certified programme has LODSW at17 and PUSH CS at18. This proves the
actual17-to18 step, without any expected keyboard key or completed handler. -/
def keyLoadState (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (.base (.base .lodsw)) 1 before

theorem key_load_memory (auxiliary : Bool) (before : State) :
    (keyLoadState auxiliary before).memory=before.memory := rfl

theorem key_load_segments (auxiliary : Bool) (before : State) :
    (keyLoadState auxiliary before).segments=before.segments := rfl

theorem key_load_flags (auxiliary : Bool) (before : State) :
    (keyLoadState auxiliary before).flags=before.flags := rfl

theorem key_load_actual_word (auxiliary : Bool) (before : State)
    (ds : before.segments .ds=inputSegment) :
    (keyLoadState auxiliary before).regs .ax=
      read16 before.memory (physical inputSegment (before.regs .si)) := by
  change read16 before.memory (physical (before.segments .ds) (before.regs .si))=_
  rw [ds]

theorem key_load_cursor (auxiliary : Bool) (before : State)
    (forward : before.flags.direction=false) :
    (keyLoadState auxiliary before).regs .si=before.regs .si+BitVec.ofNat 16 2 := by
  change before.regs .si+stringDelta before 2=_
  simp [stringDelta,forward]

theorem key_load_other_registers (auxiliary : Bool) (before : State)
    (register : Reg) (notAx : register≠.ax) (notSi : register≠.si) :
    (keyLoadState auxiliary before).regs register=before.regs register := by
  change (if register=.si then _ else
    if register=.ax then _ else before.regs register)=before.regs register
  rw [if_neg notSi,if_neg notAx]

structure KeyLoadPost (before out : State) : Prop where
  runtime : RuntimeCore.Step before out
  cpu : ArchitectureCore.Step before out
  entry : out.ip=BitVec.ofNat 16 18
  value : out.regs .ax=read16 before.memory (physical inputSegment (before.regs .si))
  cursor : out.regs .si=before.regs .si+BitVec.ofNat 16 2
  registers : ∀ register, register≠.ax → register≠.si → out.regs register=before.regs register
  stack : out.regs .sp=before.regs .sp
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  flags : out.flags=before.flags
  code : HandlerCodeLoaded out.memory

theorem key_load_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ds : before.segments .ds=inputSegment)
    (forward : before.flags.direction=false) (entry : before.ip=BitVec.ofNat 16 17)
    (auxiliary : Bool) : KeyLoadPost before (keyLoadState auxiliary before) := by
  have consumed := handler_site_fetch_prefix loaded cs .load_key entry
  change (fetch before).take 1=[0xad] at consumed
  have decodePrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0xad]++suffix)=some (.base (.base .lodsw),1) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := decodePrefix ((fetch before).drop 1)
  rw [← consumed,List.take_append_drop] at decoded
  have actual : RuntimeCore.Step before (keyLoadState auxiliary before) := by
    refine ⟨auxiliary,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,keyLoadState]
  refine ⟨actual,ArchitectureCore.base_step_lift actual,?_,key_load_actual_word auxiliary before ds,
    key_load_cursor auxiliary before forward,key_load_other_registers auxiliary before,
    key_load_other_registers auxiliary before .sp (by decide) (by decide),
    key_load_memory auxiliary before,key_load_segments auxiliary before,
    key_load_flags auxiliary before,loaded⟩
  change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 18
  rw [entry] <;> rfl

end SectorLisp.X86.FirmwareKeyboardLodswDraft

#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_memory
#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_segments
#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_flags
#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_actual_word
#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_cursor
#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_other_registers
#print axioms SectorLisp.X86.FirmwareKeyboardLodswDraft.key_load_actual
