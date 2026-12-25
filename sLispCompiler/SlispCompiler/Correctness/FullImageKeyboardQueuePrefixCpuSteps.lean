import SlispCompiler.Correctness.FullImageKeyboardQueueMemoryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/- Real saves, pushCS and popDS; no BIOS completion is supplied.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardSaveDs (st : State) : State := RuntimeCore.execute false (.pushSegment .ds) 1 st
def fullImageKeyboardSaveDi (st : State) : State := execute (.push (.reg .di)) 1 (fullImageKeyboardSaveDs st)
def fullImageKeyboardPushCs (st : State) : State := RuntimeCore.execute false (.pushSegment .cs) 1 (fullImageKeyboardSaveDi st)
def fullImageKeyboardPrivateDs (st : State) : State := RuntimeCore.execute false (.popSegment .ds) 1 (fullImageKeyboardPushCs st)

private theorem loaded_readonly {st out : State} (loaded : FullImageKeyboardQueueCodeLoaded st)
    (memory : out.memory=st.memory) : FullImageKeyboardQueueCodeLoaded out := by intro index bound;rw [memory];exact loaded index bound

private theorem keyboard_site_cpu {st : State} (site : FullImageKeyboardQueueSite)
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (entry : st.ip=BitVec.ofNat 16 (fullImageKeyboardQueueOffset site))
    (instruction : RuntimeCore.Instruction) (base : fullImageKeyboardQueueInstruction site=.base instruction) :
    ArchitectureCore.Step st (RuntimeCore.execute false instruction (fullImageKeyboardQueuePrefix site).length st) := by
  have decoded := fullImage_keyboard_queue_loaded_site_decode site loaded cs entry
  rw [base] at decoded
  exact ⟨_,_,decoded,.base false instruction _ st⟩

/-- The first four body instructions leave real saved DS/DI slots and use
only six additional stack bytes. The keyboard segment and queue data survive. -/
theorem fullImage_keyboard_queue_prefix_cpu_steps {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) :
    ArchitectureCore.Steps 4 st (fullImageKeyboardPrivateDs st) ∧
    (fullImageKeyboardPrivateDs st).ip=4 ∧
    (fullImageKeyboardPrivateDs st).segments .ds=fullImageKeyboardQueueSegment ∧
    (fullImageKeyboardPrivateDs st).regs .sp=st.regs .sp-2-2 ∧
    (∀ reg,reg≠.sp → (fullImageKeyboardPrivateDs st).regs reg=st.regs reg) ∧
    FullImageKeyboardQueueCodeLoaded (fullImageKeyboardPrivateDs st) ∧
    (∀ offset,read16 (fullImageKeyboardPrivateDs st).memory (physical fullImageKeyboardQueueSegment offset)=
      read16 st.memory (physical fullImageKeyboardQueueSegment offset)) := by
  have firstLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardSaveDs st) :=
    loaded_readonly (fullImage_keyboard_queue_boot_store_code loaded ss (offset:=st.regs .sp-2) (st.segments .ds)) rfl
  have secondLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardSaveDi st) :=
    loaded_readonly (fullImage_keyboard_queue_boot_store_code firstLoaded ss (offset:=(fullImageKeyboardSaveDs st).regs .sp-2) (st.regs .di)) rfl
  have thirdLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardPushCs st) :=
    loaded_readonly (fullImage_keyboard_queue_boot_store_code secondLoaded ss (offset:=(fullImageKeyboardSaveDi st).regs .sp-2) (st.segments .cs)) rfl
  have lastLoaded : FullImageKeyboardQueueCodeLoaded (fullImageKeyboardPrivateDs st) := loaded_readonly thirdLoaded rfl
  have ip1 : (fullImageKeyboardSaveDs st).ip=1 := by change st.ip+1=1;rw [entry];rfl
  have ip2 : (fullImageKeyboardSaveDi st).ip=2 := by change (fullImageKeyboardSaveDs st).ip+1=2;rw [ip1];rfl
  have ip3 : (fullImageKeyboardPushCs st).ip=3 := by change (fullImageKeyboardSaveDi st).ip+1=3;rw [ip2];rfl
  have ip4 : (fullImageKeyboardPrivateDs st).ip=4 := by change (fullImageKeyboardPushCs st).ip+1=4;rw [ip3];rfl
  have ds : (fullImageKeyboardPrivateDs st).segments .ds=fullImageKeyboardQueueSegment := by
    change read16 (write16 (fullImageKeyboardSaveDi st).memory
      (physical (st.segments .ss) ((fullImageKeyboardSaveDi st).regs .sp-2)) (st.segments .cs))
      (physical (st.segments .ss) ((fullImageKeyboardSaveDi st).regs .sp-2))=fullImageKeyboardQueueSegment
    rw [write16_at,cs]
  have step1 := keyboard_site_cpu .saveDs loaded cs entry (.pushSegment .ds) rfl
  have step2 := keyboard_site_cpu .saveDi firstLoaded cs ip1 (.base (.base (.core (.push (.reg .di))))) rfl
  have step3 := keyboard_site_cpu .pushCs secondLoaded cs ip2 (.pushSegment .cs) rfl
  have step4 := keyboard_site_cpu .privateDs thirdLoaded cs ip3 (.popSegment .ds) rfl
  refine ⟨.succ step1 (.succ step2 (.succ step3 (.succ step4 (.zero _)))),ip4,ds,?_,?_,lastLoaded,?_⟩
  · change st.regs .sp-2-2-2+2=st.regs .sp-2-2
    exact BitVec.sub_add_cancel _ _
  · intro reg apart
    simp [fullImageKeyboardPrivateDs,fullImageKeyboardPushCs,fullImageKeyboardSaveDi,fullImageKeyboardSaveDs,
      RuntimeCore.execute,RuntimeCore.pushSegmentData,RuntimeCore.popSegmentData,execute,setIp,setReg,storeWord,setMemory,apart]
  · intro offset
    have one := fullImage_keyboard_queue_boot_store_word (st:=st) (offset:=st.regs .sp-2) ss (st.segments .ds) offset
    have two := fullImage_keyboard_queue_boot_store_word (st:=fullImageKeyboardSaveDs st) (offset:=(fullImageKeyboardSaveDs st).regs .sp-2) ss (st.regs .di) offset
    have three := fullImage_keyboard_queue_boot_store_word (st:=fullImageKeyboardSaveDi st) (offset:=(fullImageKeyboardSaveDi st).regs .sp-2) ss (st.segments .cs) offset
    exact three.trans (two.trans one)
end SlispCompiler.Correctness
