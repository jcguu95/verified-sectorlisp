import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageEvalIngressSymbolFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageTerminalNativeEvalSymbolFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressBiosEvents
import SlispCompiler.Correctness.FullImageNativeEvalSymbolFirmwareBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_eval_ingress_symbol_firmware_bios_events_terminal {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr} {symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (nonzero : symbol≠0) (symbolBound : symbol<32768)
    (symbolWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+4*misses+13) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+4*misses+13) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      AssemblyConcrete.Eval reader printer semantic (.atom symbol) localEnvironment semantic result [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨start,middle,headEvents,found,headRun,headCore,headBios,common,headIP,regs,segments,memory,words,loaded,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_bios_events ingress biosWorld profiles haltProfile waitProfile compiled pre entry data nativeReserve platform quiet
  have middleKey : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun regs .ax).trans symbolWord
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,dispatchCount,misses,tailEvents,tailRun,tailCore,tailBios,observed,source,resultWord,resultBound,returnIP,returnSP,finalCommon,finalData,finalWords,tailQuiet,tailStub,tailMemory⟩ :=
    fullCompile_native_eval_symbol_firmware_bios_events_terminal biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled run common (stub.memory_frame memory) loaded found headIP nonzero symbolBound middleKey platform fresh
  have core := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : ingress.guardCount+(dispatchCount+4*misses+13)=ingress.guardCount+dispatchCount+4*misses+13 := by omega
  rw [count] at core bios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,dispatchCount,misses,_,RunControl.steps_trans headRun tailRun,core,bios,SectorLisp.X86.bios_execution_observed bios,
    source,resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),finalCommon,finalData,
    fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor,tailStub,tailMemory.trans memory⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_symbol_firmware_bios_events_terminal
