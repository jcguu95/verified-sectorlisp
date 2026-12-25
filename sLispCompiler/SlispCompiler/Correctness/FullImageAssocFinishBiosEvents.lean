import SlispCompiler.Correctness.FullImageAssocValue2Events
import SlispCompiler.Correctness.FullImageAssocRetResources
import SlispCompiler.Correctness.FullImageAssocCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual hit CMP/MOV/queued RET are the original CPU suffix. The SAME
endpoint therefore carries a genuine BIOS CPU trace and observed empty
service list,not merely a source empty-event or unchanged-RAM claim. -/
theorem fullCompile_assoc_finish_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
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
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,headEvents,headRun,headCore,ax,sp,common,loaded,words,headQuiet⟩ :=
    fullCompile_assoc_value2_events profiles haltProfile waitProfile compiled pre data value platform quiet
  have middleQuiet : FullImagePairlisQueuedQuiet middle middle 0xc3 387 388 := {headQuiet with inputs:=rfl}
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  obtain ⟨final,event,tailRun,tailCore,arch,returnIP,returnSP,returnRegs,finalCommon,finalData,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_ret_execution profiles haltProfile waitProfile compiled common loaded middleUpper platform middleQuiet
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
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
