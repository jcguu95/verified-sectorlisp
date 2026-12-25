import SlispCompiler.Correctness.FullImageAssocFoundLoopBiosEvents
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageAssocFoundLoopLiveEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_found_loop_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key currentEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap key currentEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=376)
    (keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next key)
    (keyWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key)
    (environmentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr currentEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final misses binding tail events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4*misses+4) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4*misses+4) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      Lisp.fetch semantic.eval.data.heap binding=some (key,result) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr binding+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.di → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x3c 383 384 := by
  induction run generalizing before with
  | @hit currentEnvironment binding tail result environmentCell bindingCell =>
    obtain ⟨final,events,execution,core,arch,ip,ax,si,di,common,words,boundary⟩ :=
      fullCompile_assoc_iteration4_live_events profiles haltProfile waitProfile compiled pre  entry environmentCell bindingCell keyBound keyWord environmentWord platform quiet
    simp only [ite_true] at boundary
    have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠SectorLisp.X86.Reg.di) (notSi : reg≠SectorLisp.X86.Reg.si) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
      rw [arch];exact (SectorLisp.X86.assoc_loop_frame before.bus.machine.arch).registers reg notDi notSi
    have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] := by
      rw [arch]
      exact fullImage_assoc_full_cpu_bios (fullCompile_assoc_loop_cpu compiled pre.runtimeWrites pre.codeSegment entry) world
    exact ⟨final,0,binding,tail,events,execution,core,bios,bindingCell,ax,si,di,regs,common,words,boundary⟩
  | @miss currentEnvironment binding tail other value result environmentCell bindingCell different tailRun ih =>
    obtain ⟨middle,headEvents,headRun,headCore,arch,ip,ax,si,di,common,words,boundary⟩ :=
      fullCompile_assoc_iteration4_live_events profiles haltProfile waitProfile compiled pre  entry environmentCell bindingCell keyBound keyWord environmentWord platform quiet
    simp only [different,ite_false] at boundary ip
    have headBios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch middle.bus.machine.arch world world [] := by
      rw [arch]
      exact fullImage_assoc_full_cpu_bios (fullCompile_assoc_loop_cpu compiled pre.runtimeWrites pre.codeSegment entry) world
    have fresh : FullImageGcRecursiveEventQuiet middle middle := {boundary with inputs:=rfl}
    obtain ⟨final,misses,foundBinding,foundTail,tailEvents,tailExecution,tailCore,tailBios,foundCell,finalAX,finalSI,finalDI,finalRegs,finalCommon,finalWords,tailQuiet⟩ :=
      ih common  ip ax si fresh
    have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠SectorLisp.X86.Reg.di) (notSi : reg≠SectorLisp.X86.Reg.si) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
      rw [finalRegs reg notDi notSi,arch];exact (SectorLisp.X86.assoc_loop_frame before.bus.machine.arch).registers reg notDi notSi
    have ready := boundary.toNativeReady.trans tailQuiet.toNativeReady
    have count : 4+(4*misses+4)=4*(misses+1)+4 := by omega
    have completeCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
    rw [count] at completeCore
    have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
    rw [count] at completeBios
    exact ⟨final,misses+1,foundBinding,foundTail,_,RunControl.steps_trans headRun tailExecution,completeCore,completeBios,
      foundCell,finalAX,finalSI,finalDI,regs,finalCommon,
      fun offset => (finalWords offset).trans (words offset),ready.queued tailQuiet.queue tailQuiet.cursor tailQuiet.entry⟩

end SlispCompiler.Correctness
