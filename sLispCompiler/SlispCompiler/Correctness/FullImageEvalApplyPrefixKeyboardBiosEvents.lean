import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageEvalApplyPrefixCpu
import SectorLisp.X86.BiosExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/-- SAME actual435 XCHG/436 POP/437 CALL334 execution is pure BIOS CPU
execution, with true440/source inputs/common, data and firmware from its actual SS store.
Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_apply_prefix_keyboard_bios_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve mark : Nat}
    {function values localEnvironment : Ptr} {keyboardCursor : SectorLisp.X86.Word}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (entry : before.bus.machine.arch.ip = 435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (floor : 4096≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary (fullImageEvalApplyPrefixReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch = SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch ∧
      FullImageApplyEntryPost image semantic before.bus.machine.arch (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch
        limit reserve function values localEnvironment mark ∧
      DataBytesLoaded image (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before (fullImageEvalApplyPrefixReturned profiles before) ∧
      FullImageTeletypeStubLoaded (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch ∧
      FullImageKeyboardEnvironment (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨events,run,core,same,post,resumed⟩ := fullCompile_eval_apply_prefix_events profiles haltProfile waitProfile compiled pre entry savedFunction valuesWord
    functionBound valuesBound savedMark savedEnvironment upper platform quiet
  have cpu := (fullCompile_eval_apply_prefix_cpu compiled pre.runtimeWrites pre.codeSegment entry).1
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch biosWorld biosWorld [] := by
    rw [same];exact SectorLisp.X86.bios_execution_base_steps cpu biosWorld
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have stored : DataBytesLoaded image (SectorLisp.X86.storeWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) 440) :=
    data.fullImage_stack_store compiled ⟨pre.representation.runtime.evaluation.heap.ds,ss,by have := pre.room.lower;omega,pre.room.upper⟩ floor
  have loaded : DataBytesLoaded image (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch := by
    rw [same];intro i byte member;rw [SectorLisp.X86.eval_apply_prep_memory entry];exact stored i byte member
  have storedStub := fullImage_teletype_stub_stack_store stub ss pre.room.upper (440 : Word)
  have finalStub : FullImageTeletypeStubLoaded (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch :=
    storedStub.memory_frame (by rw [same,SectorLisp.X86.eval_apply_prep_memory entry];rfl)
  have storedKeyboard := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp) (value:=440) ss (by have := pre.room.upper;omega)
  have finalKeyboard : FullImageKeyboardEnvironment (fullImageEvalApplyPrefixReturned profiles before).bus.machine.arch biosWorld keyboardCursor :=
    storedKeyboard.memory_frame (by rw [same,SectorLisp.X86.eval_apply_prep_memory entry];rfl)
  exact ⟨events,run,core,bios,same,post,loaded,resumed,finalStub,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_apply_prefix_keyboard_bios_events
