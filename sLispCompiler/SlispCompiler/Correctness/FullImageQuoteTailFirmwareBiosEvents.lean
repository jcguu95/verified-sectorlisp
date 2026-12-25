import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl

/- Current heap/caller execution interfaces. Original conditional proofs and
the loader snapshot remain unchanged. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_quote_tail_firmware_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (value : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result)
    (entry : before.bus.machine.arch.ip=385)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  let middle := fullImageQuoteValueReturned profiles before
  have middleArch : middle.bus.machine.arch=fullImageAssocValueArch before.bus.machine.arch := fullImage_quote_value_returned_arch profiles before
  obtain ⟨headRun,headCore⟩ := fullCompile_quote_value_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  have headCpu := fullCompile_assoc_site_runtime_cpu .value compiled pre.runtimeWrites pre.codeSegment entry
  have headBios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch middle.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict headCpu headCore) (.zero _ biosWorld)
  have middleQuiet := fullCompile_quote_value_quiet profiles compiled pre.runtimeWrites pre.codeSegment entry quiet
  have freshRet : FullImagePairlisQueuedQuiet middle middle 0xc3 387 388 := {middleQuiet with inputs:=rfl}
  have common : FullImageCallPre image semantic middle.bus.machine.arch limit reserve localEnvironment := by
    rw [middleArch];exact fullImage_assoc_value_resources pre
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [middleArch];rfl
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have middleWords (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [middleArch];exact fullImage_assoc_value_caller_word _ _
  have ax : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result := by
    rw [middleArch,fullImage_assoc_value_ax];exact value
  obtain ⟨final,event,tailRun,tailCore,arch,returnIP,returnSP,returnRegs,finalCommon,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_ret_live_execution profiles haltProfile waitProfile compiled common middleUpper platform freshRet
  have tailCpu := fullCompile_assoc_site_runtime_cpu .ret compiled common.runtimeWrites common.codeSegment freshRet.entry
  have tailBios : SectorLisp.X86.BiosExecution 1 middle.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict tailCpu tailCore) (.zero _ biosWorld)
  have bios : SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact middleWords _
  have si : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si :=
    (returnRegs .si (by decide)).trans (by rw [middleArch];rfl)
  have ready := middleQuiet.toNativeReady.trans tailQuiet.toNativeReady
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch,middleArch];rfl
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte found;rw [memory];exact data i byte found
  exact ⟨final,_,RunControl.Steps.next headRun (.next tailRun (.refl _)),
    SectorLisp.X86.ArchitectureCore.Steps.succ headCore (.succ tailCore (.zero _)),bios,SectorLisp.X86.bios_execution_observed bios,
    (returnRegs .ax (by decide)).trans ax,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),si,finalCommon,
    fun offset => (finalWords offset).trans (middleWords offset),ready.fresh tailQuiet.queue tailQuiet.cursor,stub.memory_frame memory,loaded,memory⟩

end SlispCompiler.Correctness
