import SlispCompiler.Correctness.FullImageAssocReturnBiosEvents
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageAssocFoundLoopLiveBiosEvents
import SlispCompiler.Correctness.FullImageAssocFinishLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_return_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key currentEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap key currentEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=376)
    (keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next key)
    (keyWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key)
    (environmentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr currentEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4*misses+7) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4*misses+7) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      SectorLisp.X86.observeBiosEvents world []=some world ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,misses,binding,tail,headEvents,headRun,headCore,headBios,found,ax,si,di,regs,common,words,headQuiet⟩ :=
    fullCompile_assoc_found_loop_live_bios_events world profiles haltProfile waitProfile compiled run pre  entry keyBound keyWord environmentWord platform quiet
  obtain ⟨value,resultBound⟩ := fullImage_assoc_found_value_word common.representation.runtime.evaluation found di
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := regs .sp (by decide) (by decide)
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have middleQuiet : FullImagePairlisQueuedQuiet middle middle 0x3c 383 384 := {headQuiet with inputs:=rfl}
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,returnIP,returnSP,finalCommon,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_finish_live_bios_events world profiles haltProfile waitProfile compiled common  value middleUpper platform middleQuiet
  have completeCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : (4*misses+4)+3=4*misses+7 := by omega
  rw [count] at completeCore completeBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,misses,_,RunControl.steps_trans headRun tailRun,completeCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,
    resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
