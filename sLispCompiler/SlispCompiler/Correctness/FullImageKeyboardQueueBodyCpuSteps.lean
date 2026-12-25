import SlispCompiler.Correctness.FullImageKeyboardQueuePrefixCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 300000
/- Concrete remaining six instructions of the independent RAM keyboard queue.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardCursor (st : State) : State := execute (.mov (.reg .di) (.memory (eaOfCode 6 256 true))) 4 st
def fullImageKeyboardKey (st : State) : State := execute (.mov (.reg .ax) (.memory (eaOfCode 5 0 false))) 2 (fullImageKeyboardCursor st)
def fullImageKeyboardAdvance (st : State) : State := execute (.alu .add (.reg .di) (.reg .bx)) 2 (fullImageKeyboardKey st)
def fullImageKeyboardSaveCursor (st : State) : State := execute (.mov (.memory (eaOfCode 6 256 true)) (.reg .di)) 4 (fullImageKeyboardAdvance st)
def fullImageKeyboardRestoreDi (st : State) : State := execute (.pop .di) 1 (fullImageKeyboardSaveCursor st)
def fullImageKeyboardRestoreDs (st : State) : State := RuntimeCore.execute false (.popSegment .ds) 1 (fullImageKeyboardRestoreDi st)

theorem fullImage_keyboard_queue_cursor_store_byte {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (value : Word) (point : Address)
    (below : point.toNat<196864) :
    (storeWord st .ds 256 value).memory point=st.memory point := by
  have address : (physical (st.segments .ds) 256).toNat=196864 := by rw [ds,fullImage_keyboard_private_address];rfl
  change write16 st.memory (physical (st.segments .ds) 256) value point=st.memory point
  exact write16_interval_frame (lower:=196864) (upper:=196866)
    (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) (Or.inl below)

theorem fullImage_keyboard_queue_cursor_store_code {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (ds : st.segments .ds=fullImageKeyboardQueueSegment) (value : Word) :
    FullImageKeyboardQueueCodeLoaded (storeWord st .ds 256 value) := by
  intro index bound
  rw [fullImage_keyboard_queue_cursor_store_byte ds value _ (by
    rw [fullImage_keyboard_private_address];have small : index<19 := bound
    simp only [BitVec.toNat_ofNat];omega)]
  exact loaded index bound

private theorem architecture_steps_append {n m : Nat} {st mid out : State}
    (first : ArchitectureCore.Steps n st mid) (second : ArchitectureCore.Steps m mid out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa using second
  | succ step tail ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih second)

private theorem site_cpu {st : State} (site : FullImageKeyboardQueueSite)
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (entry : st.ip=BitVec.ofNat 16 (fullImageKeyboardQueueOffset site))
    (instruction : RuntimeCore.Instruction) (base : fullImageKeyboardQueueInstruction site=.base instruction) :
    ArchitectureCore.Step st (RuntimeCore.execute false instruction (fullImageKeyboardQueuePrefix site).length st) := by
  have decoded := fullImage_keyboard_queue_loaded_site_decode site loaded cs entry
  rw [base] at decoded
  exact ⟨_,_,decoded,.base false instruction _ st⟩

/-- Every body instruction executes from loaded bytes and reaches the actual
IRET at offset18. No firmware completion history is an input. -/
theorem fullImage_keyboard_queue_tail_cpu_steps {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (entry : st.ip=4) :
    ArchitectureCore.Steps 6 st (fullImageKeyboardRestoreDs st) ∧
    (fullImageKeyboardRestoreDs st).ip=18 ∧
    FullImageKeyboardQueueCodeLoaded (fullImageKeyboardRestoreDs st) ∧
    ArchitectureCore.decode (fetch (fullImageKeyboardRestoreDs st))=some (.iret,1) := by
  have cursorLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardCursor st) := loaded
  have keyLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardKey st) := cursorLoaded
  have advanceLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardAdvance st) := keyLoaded
  have advanceDs : (fullImageKeyboardAdvance st).segments .ds=fullImageKeyboardQueueSegment := ds
  have savedLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardSaveCursor st) :=
    fullImage_keyboard_queue_cursor_store_code advanceLoaded advanceDs ((fullImageKeyboardAdvance st).regs .di)
  have diLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardRestoreDi st) := savedLoaded
  have dsLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardRestoreDs st) := diLoaded
  have ip5 : (fullImageKeyboardCursor st).ip=8 := by change st.ip+4=8;rw [entry];rfl
  have ip6 : (fullImageKeyboardKey st).ip=10 := by change (fullImageKeyboardCursor st).ip+2=10;rw [ip5];rfl
  have ip7 : (fullImageKeyboardAdvance st).ip=12 := by change (fullImageKeyboardKey st).ip+2=12;rw [ip6];rfl
  have ip8 : (fullImageKeyboardSaveCursor st).ip=16 := by change (fullImageKeyboardAdvance st).ip+4=16;rw [ip7];rfl
  have ip9 : (fullImageKeyboardRestoreDi st).ip=17 := by change (fullImageKeyboardSaveCursor st).ip+1=17;rw [ip8];rfl
  have ip10 : (fullImageKeyboardRestoreDs st).ip=18 := by change (fullImageKeyboardRestoreDi st).ip+1=18;rw [ip9];rfl
  have step5 := site_cpu .cursor loaded cs entry (.base (.base (.core (.mov (.reg .di) (.memory (eaOfCode 6 256 true)))))) rfl
  have step6 := site_cpu .key cursorLoaded cs ip5 (.base (.base (.core (.mov (.reg .ax) (.memory (eaOfCode 5 0 false)))))) rfl
  have step7 := site_cpu .advance keyLoaded cs ip6 (.base (.base (.core (.alu .add (.reg .di) (.reg .bx))))) rfl
  have step8 := site_cpu .saveCursor advanceLoaded cs ip7 (.base (.base (.core (.mov (.memory (eaOfCode 6 256 true)) (.reg .di))))) rfl
  have step9 := site_cpu .restoreDi savedLoaded cs ip8 (.base (.base (.core (.pop .di)))) rfl
  have step10 := site_cpu .restoreDs diLoaded cs ip9 (.popSegment .ds) rfl
  have tail : ArchitectureCore.Steps 6 st (fullImageKeyboardRestoreDs st) :=
    .succ step5 (.succ step6 (.succ step7 (.succ step8 (.succ step9 (.succ step10 (.zero _))))))
  refine ⟨?_,ip10,dsLoaded,?_⟩
  · exact tail
  · exact fullImage_keyboard_queue_loaded_site_decode .iret dsLoaded cs ip10

/-- The AX result is the word actually read from the independently represented
queue, before the cursor store. It is not injected by the harness. -/
theorem fullImage_keyboard_queue_tail_key {st : State} {cursor key : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (entry : st.ip=4)
    (cursorWord : read16 st.memory (physical fullImageKeyboardQueueSegment 256)=cursor)
    (keyWord : read16 st.memory (physical fullImageKeyboardQueueSegment cursor)=key) :
    (fullImageKeyboardRestoreDs st).regs .ax=key := by
  have di : (fullImageKeyboardCursor st).regs .di=cursor := by
    change read16 st.memory
      (physical (st.segments .ds) 256)=cursor
    rw [ds,cursorWord]
  have ax : (fullImageKeyboardKey st).regs .ax=key := by
    change read16 st.memory
      (physical (st.segments .ds) ((fullImageKeyboardCursor st).regs .di+0+0))=key
    rw [ds,di]
    simpa using keyWord
  exact ax

/-- Prefix and tail compose to all ten actual body instructions. -/
theorem fullImage_keyboard_queue_body_cpu_steps {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) :
    ArchitectureCore.Steps 10 st (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)) ∧
    (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).ip=18 ∧
    FullImageKeyboardQueueCodeLoaded (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)) ∧
    ArchitectureCore.decode (fetch (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)))=some (.iret,1) := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  have tail := fullImage_keyboard_queue_tail_cpu_steps pref.2.2.2.2.2.1 cs pref.2.2.1 pref.2.1
  exact ⟨architecture_steps_append pref.1 tail.1,tail.2⟩

/-- The independent initial RAM words determine the actual full body AX. -/
theorem fullImage_keyboard_queue_body_key {st : State} {cursor key : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0)
    (cursorWord : read16 st.memory (physical fullImageKeyboardQueueSegment 256)=cursor)
    (keyWord : read16 st.memory (physical fullImageKeyboardQueueSegment cursor)=key) :
    (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).regs .ax=key := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  exact fullImage_keyboard_queue_tail_key pref.2.2.2.2.2.1 cs pref.2.2.1 pref.2.1
    ((pref.2.2.2.2.2.2 256).trans cursorWord) ((pref.2.2.2.2.2.2 cursor).trans keyWord)
end SlispCompiler.Correctness
