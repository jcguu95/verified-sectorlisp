import SlispCompiler.Correctness.FullImageEvlisHeadPreludeKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvlisKeyboardSitesBiosEvents
import SlispCompiler.Correctness.FullImageEvlisHeadPreludeBiosEvents
import SlispCompiler.Correctness.FullImageEvlisDispatchQueueBiosEvents
/- Firmware-bearing actual endpoints. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/-- Source non-NIL dispatch constructs the real head Eval entry409. The
saved CDR/true234/common resources belong to the SAME five-step execution. -/
theorem fullCompile_evlis_nonempty_head5_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment items head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 4+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (cell : AssemblyLisp.fetch semantic.eval items=some (head,tail))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (entry : before.bus.machine.arch.ip=223)
    (itemsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next items) (nonNil : items≠.atom 0)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next head ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=234 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next tail ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  have wordNonNil : before.bus.machine.arch.regs .di≠0 := by
    intro zero
    have equal : SectorLisp.X86.encodePtr items=SectorLisp.X86.encodePtr (.atom 0) := itemsWord.symm.trans zero
    exact nonNil (SectorLisp.X86.encodePtr_injective pre.representation.runtime.evaluation.heap.capacity itemsBound (by change 0<32768;decide) equal)
  obtain ⟨middle,headEvents,headRun,headCore,headBios,headArch,headIP,headRegs,headCommon,headData,headWords,headReady,headNil,headNonNil⟩ :=
    fullCompile_evlis_dispatch2_queued_bios_events biosWorld false profiles haltProfile waitProfile compiled pre data entry platform quiet
  have middleWord : middle.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items := by rw [headRegs];exact itemsWord
  have middleStub : FullImageTeletypeStubLoaded middle.bus.machine.arch := stub.memory_frame (by
    rw [headArch];exact (SectorLisp.X86.evlis_dispatch_frame false before.bus.machine.arch).memory)
  have middleKeyboard := keyboard.memory_frame (show middle.bus.machine.arch.memory=before.bus.machine.arch.memory by rw [headArch];exact (SectorLisp.X86.evlis_dispatch_frame false before.bus.machine.arch).memory)
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,ip,ax,headBound,di,sp,returnWord,savedTail,tailBound,common,loaded,words,tailQuiet,tailStub,tailKeyboard⟩ :=
    fullCompile_evlis_head_prelude3_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled headCommon middleStub middleKeyboard headData covered nativeReserve cell middleWord platform
      {headNonNil wordNonNil with inputs:=rfl}
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2-2 := by rw [sp,headRegs]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (words offset (by rw [headRegs];exact above) bounded).trans (headWords offset)
  have bios : SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,bios,ip,ax,headBound,
    di,stack,returnWord,savedTail,tailBound,common,loaded,callers,{tailQuiet with inputs:=tailQuiet.inputs.trans (headNonNil wordNonNil).inputs},tailStub,tailKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_nonempty_head5_keyboard_bios_events
