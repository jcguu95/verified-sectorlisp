import SlispCompiler.Correctness.FullImageAssocFinishBiosEvents
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageAssocValue2LiveEvents
import SlispCompiler.Correctness.FullImageAssocRetLiveResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_finish_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    
    (value : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x3c 383 384) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      SectorLisp.X86.observeBiosEvents world []=some world ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headEvents,headRun,headCore,ax,sp,common,words,headQuiet⟩ :=
    fullCompile_assoc_value2_live_events profiles haltProfile waitProfile compiled pre  value platform quiet
  have middleQuiet : FullImagePairlisQueuedQuiet middle middle 0xc3 387 388 := {headQuiet with inputs:=rfl}
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  obtain ⟨final,event,tailRun,tailCore,arch,returnIP,returnSP,returnRegs,finalCommon,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_ret_execution_live profiles haltProfile waitProfile compiled common  middleUpper platform middleQuiet
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans headCore (.succ tailCore (.zero _))
  have cpu := fullCompile_assoc_finish_cpu compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have same : final.bus.machine.arch=SectorLisp.X86.assocFinish3 before.bus.machine.arch := SectorLisp.X86.ArchitectureCore.full_trace_exact cpu core
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] := by
    rw [same];exact fullImage_assoc_full_cpu_bios cpu world
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,_,RunControl.steps_trans headRun (.next tailRun (.refl _)),core,bios,SectorLisp.X86.bios_execution_observed bios,
    (returnRegs .ax (by decide)).trans ax,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
