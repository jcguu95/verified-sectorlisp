import SlispCompiler.Correctness.FullImageTerminalRetBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressNilFirmwareBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Repair the exact outermost NIL path through native dispatch and RET468.
   Original guard/dispatch executions are reused; the terminal stack frame
   permits the actual restored stackTop. Aided by Muse Spark and Codex. -/
theorem fullCompile_nil_ret_terminal_firmware_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=468)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨final,event,run,core,arch,ip,sp,regs,common,loaded,words,resumed⟩ :=
    fullCompile_nil_ret_terminal_events profiles haltProfile waitProfile compiled pre data entry platform quiet
  have cpu := fullCompile_gc_ret_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  exact ⟨final,event,run,core,bios,arch,ip,sp,regs,common,loaded,words,resumed,stub.memory_frame memory,memory⟩

theorem fullCompile_native_nil_eval_terminal_firmware_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve start : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (nil : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (dispatchCount+4) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (dispatchCount+4) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      AssemblyConcrete.Eval reader printer semantic (.atom 0) localEnvironment semantic (.atom 0) [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  have zero : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 0 := nil
  have atom : (before.bus.machine.arch.regs .ax).toNat<32768 := by rw [zero];decide
  have miss := fullCompile_native_atom_dispatch_miss compiled atom
  have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start := quiet.cursor.trans entry
  obtain ⟨middle,dispatchCount,headEvents,headRun,headCore,headBios,headObserved,headIP,common,loaded,regs,segments,memory,words,headQuiet⟩ :=
    fullCompile_native_dispatch_miss_runtime_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre data found entry quiet.queue next miss platform quiet.toNativeReady
  simp only [zero,ite_true] at headCore headBios headIP
  have ip : middle.bus.machine.arch.ip=468 := headIP
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have headFresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,event,tailRun,tailCore,tailBios,arch,returnIP,returnSP,returnRegs,finalCommon,finalData,finalWords,tailQuiet,tailStub,tailMemory⟩ :=
    fullCompile_nil_ret_terminal_firmware_bios_events biosWorld profiles haltProfile waitProfile compiled common (stub.memory_frame memory) loaded ip platform headFresh
  have finalIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact words _
  have finalRegs (reg : SectorLisp.X86.Reg) (distinct : reg≠SectorLisp.X86.Reg.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (returnRegs reg distinct).trans (congrFun regs reg)
  have completeReady := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  have bios : SectorLisp.X86.BiosExecution (dispatchCount+4) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa [Nat.add_assoc] using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,dispatchCount,_,RunControl.steps_trans headRun (.next tailRun (.refl _)),
    by simpa only [Nat.add_assoc] using fullImageGcArchitectureCore_steps_trans headCore (.succ tailCore (.zero _)),
    bios,SectorLisp.X86.bios_execution_observed bios,.nil _ _,(finalRegs .ax (by decide)).trans nil,finalIP,returnSP.trans (congrArg (fun value : Word => value+2) sp),finalRegs,
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),completeReady.fresh tailQuiet.queue tailQuiet.cursor,tailStub,tailMemory.trans memory⟩

theorem fullCompile_eval_ingress_nil_terminal_firmware_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (nil : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+4) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+4) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      AssemblyConcrete.Eval reader printer semantic (.atom 0) localEnvironment semantic (.atom 0) [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨start,middle,headEvents,found,headRun,headCore,headBios,common,ip,regs,segments,memory,words,loaded,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_bios_events ingress biosWorld profiles haltProfile waitProfile compiled pre entry data nativeReserve platform quiet
  have headNil : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) := (congrFun regs .ax).trans nil
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,dispatchCount,tailEvents,tailRun,tailCore,tailBios,observed,source,result,returnIP,returnSP,returnRegs,finalCommon,finalData,finalWords,tailQuiet,tailStub,tailMemory⟩ :=
    fullCompile_native_nil_eval_terminal_firmware_bios_events biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled common (stub.memory_frame memory) loaded found ip headNil platform fresh
  have finalIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact words _
  have core := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : ingress.guardCount+(dispatchCount+4)=ingress.guardCount+dispatchCount+4 := by omega
  rw [count] at core bios
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,dispatchCount,_,RunControl.steps_trans headRun tailRun,core,bios,SectorLisp.X86.bios_execution_observed bios,
    source,result,finalIP,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    fun reg distinct => (returnRegs reg distinct).trans (congrFun regs reg),finalCommon,finalData,
    fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor,tailStub,tailMemory.trans memory⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_nil_ret_terminal_firmware_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_native_nil_eval_terminal_firmware_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_nil_terminal_firmware_bios_events
