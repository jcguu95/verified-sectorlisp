import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageNativeCons7SourceCpuEvents
import SlispCompiler.Correctness.FullImageConsPatchCpuResources
import SlispCompiler.Correctness.FullImageConsGuard3CpuEvents
import SlispCompiler.Correctness.FullImageConsHeapGuard3CpuEvents

import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The actual fourteen-instruction allocation and return also produce the
external memory frame and preserve the loaded BIOS bytes. This is the same
event endpoint as the source result, resources and real caller return.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_cons14_cpu_keyboard_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment p q : Ptr} {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=240)
    (nativeReserve : 15904≤reserve) (capacity : semantic.eval.data.next+1<8192)
    (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (car : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr p) (cdr : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q)
    (hp : SectorLisp.X86.PtrInHeap semantic.eval.data.next p) (hq : SectorLisp.X86.PtrInHeap semantic.eval.data.next q)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc semantic p q) final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨target,patched,patchEvent,found,targetBound,patchRun,patchCore,patchCommon,patchIp,patchQuiet,patchFrame⟩ :=
    fullCompile_cons_patch_common_cpu_events profiles haltProfile waitProfile compiled pre entry platform quiet
  have patchData : DataBytesLoaded image patched.bus.machine.arch := by intro i byte member;rw [patchFrame.memory];exact data i byte member
  obtain ⟨stacked,stackEvents,stackRun,stackCore,stackCommon,stackData,stackIp,stackRegs,stackSegments,stackMemory,stackWords,stackQuiet⟩ :=
    fullCompile_cons_guard3_cpu_events (before := patched) profiles haltProfile waitProfile compiled patchCommon patchData nativeReserve
      found patchIp platform {patchQuiet with inputs := rfl}
  obtain ⟨allocated,heapEvents,heapRun,heapCore,heapCommon,heapData,heapIp,heapRegs,heapSegments,heapMemory,heapWords,heapQuiet⟩ :=
    fullCompile_cons_heap_guard3_cpu_events (before := stacked) profiles haltProfile waitProfile compiled stackCommon stackData capacity found rfl stackIp
      platform {stackQuiet with inputs := rfl}
  have regs : allocated.bus.machine.arch.regs=before.bus.machine.arch.regs := heapRegs.trans (stackRegs.trans patchFrame.regs)
  have words (offset : Word) : SectorLisp.X86.loadWord allocated.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (heapWords offset).trans ((stackWords offset).trans (patchFrame.stackWord offset))
  have ip : allocated.bus.machine.arch.ip=BitVec.ofNat 16 (target+24) := by
    simpa only [Nat.add_assoc,show 12+12=24 by rfl] using heapIp
  obtain ⟨final,lastEvents,lastRun,lastCore,lastCommon,lastIp,lastAx,lastDi,lastSi,lastSp,lastMemory,lastData,lastWords,lastQuiet⟩ :=
    fullCompile_native_cons7_source_cpu_events (before := allocated) profiles haltProfile waitProfile compiled heapCommon heapData capacity staticBound
      ((congrFun regs .di).trans car) ((congrFun regs .ax).trans cdr) hp hq (by rw [regs];exact upper) found ip
      platform {heapQuiet with inputs := rfl}
  have returnWord := lastIp.trans ((words _).trans (congrArg (fun offset : Word => SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) (congrFun regs .sp)))
  have sameMemory : allocated.bus.machine.arch.memory=before.bus.machine.arch.memory :=
    heapMemory.trans (stackMemory.trans patchFrame.memory)
  have allocationFrame := fullImage_firmware_cons_memory_frame heapCommon.representation.runtime.evaluation.heap
    heapCommon.bx capacity
  have frame : FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch :=
    (FullImageFirmwareMemoryFrame.of_memory sameMemory).trans
      (allocationFrame.trans (FullImageFirmwareMemoryFrame.of_memory lastMemory))
  have cpu : SectorLisp.X86.RuntimeCore.Steps 14 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans (.succ patchCore (.zero _)) (fullImageConsCpu_steps_trans stackCore (fullImageConsCpu_steps_trans heapCore lastCore))
  exact ⟨final,_,RunControl.steps_trans (.next patchRun (.refl _)) (RunControl.steps_trans stackRun (RunControl.steps_trans heapRun lastRun)),
    cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu biosWorld,
    lastCommon,returnWord,lastAx,lastDi,lastSi.trans (congrFun regs .si),lastSp.trans (congrArg (fun w : Word => w+2) (congrFun regs .sp)),
    lastData,fun offset bounded => (lastWords offset bounded).trans (words offset),
    {lastQuiet with inputs := lastQuiet.inputs.trans (heapQuiet.inputs.trans (stackQuiet.inputs.trans patchQuiet.inputs))},frame,frame.teletype stub,frame.keyboard_environment keyboard rfl⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_cons14_cpu_keyboard_bios_events
