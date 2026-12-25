import SlispCompiler.Correctness.FullImageAssocReturnBiosEvents
import SlispCompiler.Correctness.FullImageAssocEnterResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Full runtime Assoc374 entry,all source misses and actual hit return share
SAME event/Core/BIOS execution. Source precondition supplies the real DX/SI
environment. The external world is preserved by certified CPU instructions. -/
theorem fullCompile_assoc_enter_return_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap key localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=374)
    (keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next key)
    (keyWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4*misses+8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4*misses+8) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      SectorLisp.X86.observeBiosEvents world []=some world ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,event,headRun,headCore,headIP,headSI,headRegs,common,loaded,words,headQuiet⟩ :=
    fullCompile_assoc_enter_source_events profiles haltProfile waitProfile compiled pre data entry platform quiet
  have cpu := fullCompile_assoc_site_cpu .enter compiled pre.runtimeWrites pre.codeSegment entry
  have same : middle.bus.machine.arch=SectorLisp.X86.assocEnter before.bus.machine.arch :=
    SectorLisp.X86.ArchitectureCore.full_trace_exact (SectorLisp.X86.FullCore.Steps.succ cpu (SectorLisp.X86.FullCore.Steps.zero _))
      (SectorLisp.X86.ArchitectureCore.Steps.succ headCore (SectorLisp.X86.ArchitectureCore.Steps.zero _))
  have headBios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch middle.bus.machine.arch world world [] := by
    rw [same];exact fullImage_assoc_full_cpu_bios (SectorLisp.X86.FullCore.Steps.succ cpu (SectorLisp.X86.FullCore.Steps.zero _)) world
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := headRegs .sp (by decide)
  have headKey : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key := (headRegs .ax (by decide)).trans keyWord
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have middleQuiet : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,misses,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,resultBound,returnIP,returnSP,finalCommon,finalData,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_return_bios_events world profiles haltProfile waitProfile compiled run common loaded headIP keyBound headKey headSI middleUpper platform middleQuiet
  have completeCore := fullImageGcArchitectureCore_steps_trans (SectorLisp.X86.ArchitectureCore.Steps.succ headCore (SectorLisp.X86.ArchitectureCore.Steps.zero _)) tailCore
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : 1+(4*misses+7)=4*misses+8 := by omega
  rw [count] at completeCore completeBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,misses,_,RunControl.steps_trans (.next headRun (.refl _)) tailRun,completeCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,
    resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
