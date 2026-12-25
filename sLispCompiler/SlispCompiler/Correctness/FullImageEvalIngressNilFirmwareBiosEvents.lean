import SlispCompiler.Correctness.FullImageEvalIngressBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalFirmwareBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_eval_ingress_nil_firmware_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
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
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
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
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨start,middle,headEvents,found,headRun,headCore,headBios,common,ip,regs,segments,memory,words,loaded,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_bios_events ingress biosWorld profiles haltProfile waitProfile compiled pre entry data nativeReserve platform quiet
  have headNil : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) := (congrFun regs .ax).trans nil
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have headUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,dispatchCount,tailEvents,tailRun,tailCore,tailBios,observed,source,result,returnIP,returnSP,returnRegs,finalCommon,finalData,finalWords,tailQuiet,tailStub,tailMemory⟩ :=
    fullCompile_native_nil_eval_firmware_bios_events biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled common (stub.memory_frame memory) loaded found ip headNil headUpper platform fresh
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
