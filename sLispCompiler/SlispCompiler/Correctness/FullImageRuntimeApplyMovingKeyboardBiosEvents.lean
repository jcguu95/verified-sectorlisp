import SlispCompiler.Correctness.FullImageEvalApplyPrefixKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageOrdinaryQuietRebase
import SlispCompiler.Correctness.FullImageGcPaddingPre
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- The actual435 XCHG/POP/CALL334 invokes a specific source Apply child goal.
The actual returned private cursor, real440 stack frame and firmware feed the GC
interface with unchanged source reserve. Aided by Muse Spark and Codex. -/
theorem fullCompile_runtime_apply_moving_keyboard_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit sourceReserve spareReserve mark : Nat}
    {function values localEnvironment result : Ptr} {keyboardCursor : SectorLisp.X86.Word} {observations : List SectorLisp.X86.BiosEvent}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (child : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output
      function values localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image input before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (entry : before.bus.machine.arch.ip=435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap input.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap input.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4)=SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5<32768)
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (3+count) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (3+count) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      final.bus.machine.arch.ip=440 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧ SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      FullImageExecutionPre image output final.bus.machine.arch limit (15904+sourceReserve+spareReserve) ∧
      FullImageGcPaddingPre image output final.bus.machine.arch limit (15904+sourceReserve+spareReserve) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat+2≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell mark ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr localEnvironment ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨prefixEvents,prefixRun,prefixCore,prefixBios,prefixArch,prefixPost,prefixData,prefixQuiet,prefixStub,prefixKeyboard⟩ :=
    fullCompile_eval_apply_prefix_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled pre stub keyboard entry savedFunction valuesWord
      functionBound valuesBound savedMark savedEnvironment upper data (by have := pre.room.lower;omega) platform quiet
  let callee := fullImageEvalApplyPrefixReturned profiles before
  obtain ⟨final,count,applyEvents,finalCursor,applyRun,applyCore,applyBios,meaning,post,loaded,finalKeyboard⟩ :=
    child spareReserve callee keyboardCursor prefixPost.common prefixStub prefixData prefixKeyboard prefixPost.entry prefixPost.functionWord prefixPost.valuesWord
      functionBound valuesBound (by rw [prefixPost.stack];omega) staticBound invariant platform prefixQuiet.rebase
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,prefixPost.stack]
  have caller : final.bus.machine.arch.ip=440 := post.returnIP.trans prefixPost.returnWord
  have number : (before.bus.machine.arch.regs .sp+2).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl];omega
  have number4 : (before.bus.machine.arch.regs .sp+4).toNat=(before.bus.machine.arch.regs .sp).toNat+4 := by
    simp only [BitVec.toNat_add,show (4 : Word).toNat=4 by rfl];omega
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat+2≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (post.callerWords offset (by rw [prefixPost.stack];omega) bounded).trans (prefixPost.callerWords offset above bounded)
  have mark : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell mark := by
    rw [post.returnSP]
    exact (post.callerWords _ (by rw [prefixPost.stack,number];omega) (by rw [prefixPost.stack,number];omega)).trans prefixPost.savedMark
  have savedEnv : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr localEnvironment := by
    rw [post.returnSP,show callee.bus.machine.arch.regs .sp+2+2=callee.bus.machine.arch.regs .sp+4 by simp only [BitVec.add_assoc];rfl]
    exact (post.callerWords _ (by rw [prefixPost.stack,number4];omega) (by rw [prefixPost.stack,number4];omega)).trans prefixPost.savedEnvironment
  exact ⟨final,count,_,finalCursor,RunControl.steps_trans prefixRun applyRun,fullImageGcArchitectureCore_steps_trans prefixCore applyCore,
    by simpa using SectorLisp.X86.bios_execution_append prefixBios applyBios,meaning,caller,stack,post.resultWord,post.resultBound,
    post.common,post.common.toGcPaddingPre,loaded,post.firmware,callers,mark,savedEnv,
    {post.quiet with inputs:=post.quiet.inputs.trans prefixQuiet.inputs},finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_runtime_apply_moving_keyboard_bios_events
