import SlispCompiler.Correctness.FullImageQuoteValueQueue
import SlispCompiler.Correctness.FullImageAssocValue2Events
import SlispCompiler.Correctness.FullImageAssocRetResources
import SlispCompiler.Correctness.FullImageAssocCpuSteps
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Real original Assoc/Car RAM decoding supplies a RuntimeCore CPU witness.
No chosen event successor or successful trace is required as a premise. -/
theorem fullCompile_assoc_site_runtime_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (site : SectorLisp.X86.AssocSite) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (SectorLisp.X86.assocSiteOffset site)) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.assocSiteInstruction site) (SectorLisp.X86.assocSiteLength site) st) :=
  SectorLisp.X86.RuntimeCore.base_step_lift
    ⟨false,SectorLisp.X86.LogicCore.base_step_all_choices (fullCompile_assoc_site_cpu site compiled runtime cs entry) false⟩

/-- Fresh actual MOV385 and natural queued RET387 read the genuine value and
caller word,returning in the SAME event/Core/BIOS trace with full resources. -/
theorem fullCompile_quote_tail_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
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
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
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
  have loaded : DataBytesLoaded image middle.bus.machine.arch := by rw [middleArch];exact data
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [middleArch];rfl
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have middleWords (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [middleArch];exact fullImage_assoc_value_caller_word _ _
  have ax : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result := by
    rw [middleArch,fullImage_assoc_value_ax];exact value
  obtain ⟨final,event,tailRun,tailCore,arch,returnIP,returnSP,returnRegs,finalCommon,finalData,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_ret_execution profiles haltProfile waitProfile compiled common loaded middleUpper platform freshRet
  have tailCpu := fullCompile_assoc_site_runtime_cpu .ret compiled common.runtimeWrites common.codeSegment freshRet.entry
  have tailBios : SectorLisp.X86.BiosExecution 1 middle.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict tailCpu tailCore) (.zero _ biosWorld)
  have bios : SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact middleWords _
  have ready := middleQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,_,RunControl.Steps.next headRun (.next tailRun (.refl _)),
    SectorLisp.X86.ArchitectureCore.Steps.succ headCore (.succ tailCore (.zero _)),bios,SectorLisp.X86.bios_execution_observed bios,
    (returnRegs .ax (by decide)).trans ax,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),finalCommon,finalData,
    fun offset => (finalWords offset).trans (middleWords offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
