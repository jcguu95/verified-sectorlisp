import SlispCompiler.Correctness.FullImageAssocFoundLoopBiosEvents
import SlispCompiler.Correctness.FullImageAssocFinishBiosEvents
import SlispCompiler.Correctness.FullImageAssocReturnBiosEvents
import SlispCompiler.Correctness.FullImageAssocEnterReturnBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual source Assoc induction retains whole RAM equality across every miss, hit, entry and caller return. Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_found_loop_memory_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key currentEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap key currentEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=376)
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
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x3c 383 384 ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  induction run generalizing before with
  | @hit currentEnvironment binding tail result environmentCell bindingCell =>
    obtain ⟨final,events,execution,core,arch,ip,ax,si,di,common,loaded,words,boundary⟩ :=
      fullCompile_assoc_iteration4_events profiles haltProfile waitProfile compiled pre data entry environmentCell bindingCell keyBound keyWord environmentWord platform quiet
    simp only [ite_true] at boundary
    have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠SectorLisp.X86.Reg.di) (notSi : reg≠SectorLisp.X86.Reg.si) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
      rw [arch];exact (SectorLisp.X86.assoc_loop_frame before.bus.machine.arch).registers reg notDi notSi
    have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] := by
      rw [arch]
      exact fullImage_assoc_full_cpu_bios (fullCompile_assoc_loop_cpu compiled pre.runtimeWrites pre.codeSegment entry) world
    exact ⟨final,0,binding,tail,events,execution,core,bios,bindingCell,ax,si,di,regs,common,loaded,words,boundary,
      (by rw [arch];exact (SectorLisp.X86.assoc_loop_frame before.bus.machine.arch).memory)⟩
  | @miss currentEnvironment binding tail other value result environmentCell bindingCell different tailRun ih =>
    obtain ⟨middle,headEvents,headRun,headCore,arch,ip,ax,si,di,common,loaded,words,boundary⟩ :=
      fullCompile_assoc_iteration4_events profiles haltProfile waitProfile compiled pre data entry environmentCell bindingCell keyBound keyWord environmentWord platform quiet
    simp only [different,ite_false] at boundary ip
    have headBios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch middle.bus.machine.arch world world [] := by
      rw [arch]
      exact fullImage_assoc_full_cpu_bios (fullCompile_assoc_loop_cpu compiled pre.runtimeWrites pre.codeSegment entry) world
    have fresh : FullImageGcRecursiveEventQuiet middle middle := {boundary with inputs:=rfl}
    obtain ⟨final,misses,foundBinding,foundTail,tailEvents,tailExecution,tailCore,tailBios,foundCell,finalAX,finalSI,finalDI,finalRegs,finalCommon,finalData,finalWords,tailQuiet,tailMemory⟩ :=
      ih common loaded ip ax si fresh
    have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠SectorLisp.X86.Reg.di) (notSi : reg≠SectorLisp.X86.Reg.si) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
      rw [finalRegs reg notDi notSi,arch];exact (SectorLisp.X86.assoc_loop_frame before.bus.machine.arch).registers reg notDi notSi
    have ready := boundary.toNativeReady.trans tailQuiet.toNativeReady
    have count : 4+(4*misses+4)=4*(misses+1)+4 := by omega
    have completeCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
    rw [count] at completeCore
    have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
    rw [count] at completeBios
    exact ⟨final,misses+1,foundBinding,foundTail,_,RunControl.steps_trans headRun tailExecution,completeCore,completeBios,
      foundCell,finalAX,finalSI,finalDI,regs,finalCommon,finalData,
      fun offset => (finalWords offset).trans (words offset),ready.queued tailQuiet.queue tailQuiet.cursor tailQuiet.entry,(by rw [tailMemory,arch];exact (SectorLisp.X86.assoc_loop_frame before.bus.machine.arch).memory)⟩


theorem fullCompile_assoc_finish_memory_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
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
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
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
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor,(by rw [same];exact (SectorLisp.X86.assoc_finish_result before.bus.machine.arch).2.2.2.1)⟩


theorem fullCompile_assoc_return_memory_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key currentEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap key currentEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=376)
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
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨middle,misses,binding,tail,headEvents,headRun,headCore,headBios,found,ax,si,di,regs,common,loaded,words,headQuiet,headMemory⟩ :=
    fullCompile_assoc_found_loop_memory_bios_events world profiles haltProfile waitProfile compiled run pre data entry keyBound keyWord environmentWord platform quiet
  obtain ⟨value,resultBound⟩ := fullImage_assoc_found_value_word common.representation.runtime.evaluation found di
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := regs .sp (by decide) (by decide)
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have middleQuiet : FullImagePairlisQueuedQuiet middle middle 0x3c 383 384 := {headQuiet with inputs:=rfl}
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,returnIP,returnSP,finalCommon,finalData,finalWords,tailQuiet,tailMemory⟩ :=
    fullCompile_assoc_finish_memory_bios_events world profiles haltProfile waitProfile compiled common loaded value middleUpper platform middleQuiet
  have completeCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : (4*misses+4)+3=4*misses+7 := by omega
  rw [count] at completeCore completeBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,misses,_,RunControl.steps_trans headRun tailRun,completeCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,
    resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor,tailMemory.trans headMemory⟩


theorem fullCompile_assoc_enter_return_memory_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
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
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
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
  obtain ⟨final,misses,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,resultBound,returnIP,returnSP,finalCommon,finalData,finalWords,tailQuiet,tailMemory⟩ :=
    fullCompile_assoc_return_memory_bios_events world profiles haltProfile waitProfile compiled run common loaded headIP keyBound headKey headSI middleUpper platform middleQuiet
  have completeCore := fullImageGcArchitectureCore_steps_trans (SectorLisp.X86.ArchitectureCore.Steps.succ headCore (SectorLisp.X86.ArchitectureCore.Steps.zero _)) tailCore
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : 1+(4*misses+7)=4*misses+8 := by omega
  rw [count] at completeCore completeBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,misses,_,RunControl.steps_trans (.next headRun (.refl _)) tailRun,completeCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,
    resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor,tailMemory.trans (by rw [same];rfl)⟩

end SlispCompiler.Correctness
