import SlispCompiler.Correctness.FullImageEvalEntryBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuard3LiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuardDispatch4LiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalPatchLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-resource execution; initial heap snapshot is not an execution premise.
Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_patch_guard5_live_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=409)
    (boundary : FullImageStackBoundary before.bus.machine.arch) (nativeReserve : 15904≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target, ∃ final : InputControl.State Memory, ∃ events,
      lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headEvents,headRun,headCore,headBios,headArch,common,headWords,headQuiet⟩ :=
    fullCompile_eval_patch_fresh_live_bios_events biosWorld profiles haltProfile waitProfile compiled pre  entry platform quiet
  have ip : middle.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) := by rw [headArch];rfl
  have regs : middle.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [headArch];rfl
  have segments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [headArch];rfl
  have memory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [headArch];rfl
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨target,final,tailEvents,found,tailRun,tailCore,tailBios,finalCommon,finalIP,finalRegs,finalSegments,finalMemory,tailWords,tailQuiet⟩ :=
    fullCompile_eval_guard_dispatch4_live_bios_events biosWorld profiles haltProfile waitProfile compiled common ip (boundary.readonly memory segments) nativeReserve platform fresh
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  have bios : SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨target,final,_,found,RunControl.steps_trans headRun tailRun,
    fullImageGcArchitectureCore_steps_trans headCore tailCore,bios,finalCommon,finalIP,
    finalRegs.trans regs,finalSegments.trans segments,finalMemory.trans memory,
    fun offset => (tailWords offset).trans (headWords offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
