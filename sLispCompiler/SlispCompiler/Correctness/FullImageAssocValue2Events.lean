import SlispCompiler.Correctness.FullImageAssocSkipQueue
import SlispCompiler.Correctness.FullImageAssocValueQueue
import SlispCompiler.Correctness.FullImageAssocFoundValueWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_assoc_value_ax (st : ArchitecturalState) :
    (fullImageAssocValueArch st).regs .ax=SectorLisp.X86.loadWord st .ds (st.regs .di) := by
  simp [fullImageAssocValueArch,fullImageEvCadrMovArch,fullImageEvCadrMovReg,fullImageEvCadrMovValue,
    fullImageEvCadrMovAddress,fullImageEvCadrMovEA,ExecutionData.advance,ControlFlow.nextIP,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.loadWord,operandAddress,effectiveOffset,EA16.defaultSegment]

/-- Two actual instructions consume the source hit and load its value into AX.
The natural C3 queue remains at387; no successful RET history is assumed. -/
theorem fullCompile_assoc_value2_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (value : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x3c 383 384) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xc3 387 388 := by
  let middle := fullImageAssocSkipReturned profiles before
  have mArch : middle.bus.machine.arch=fullImageAssocSkipArch before.bus.machine.arch := fullImage_assoc_skip_returned_arch profiles before
  have mMemory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [mArch];rfl
  have mSegments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [mArch];rfl
  have mRegs : middle.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [mArch];rfl
  have mDirection : middle.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [mArch];rfl
  have common := pre.readonly_control mMemory mSegments mRegs mDirection
  have loaded : DataBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [mMemory];exact data i byte member
  have mValue : SectorLisp.X86.loadWord middle.bus.machine.arch .ds (middle.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result := by
    unfold SectorLisp.X86.loadWord at *;rw [mMemory,mSegments,mRegs];exact value
  have mWords (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [mMemory,mSegments]
  obtain ⟨firstRun,firstCore⟩ := fullCompile_assoc_skip_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have mQuiet := fullCompile_assoc_skip_quiet profiles compiled pre.runtimeWrites pre.codeSegment quiet
  have mOwnQuiet : FullImagePairlisQueuedQuiet middle middle 0x8b 385 386 := {mQuiet with inputs:=rfl}
  obtain ⟨secondRun,secondCore⟩ := fullCompile_assoc_value_events profiles haltProfile waitProfile compiled common.runtimeWrites common.codeSegment platform mOwnQuiet
  let final := fullImageAssocValueReturned profiles middle
  have fArch : final.bus.machine.arch=fullImageAssocValueArch middle.bus.machine.arch := fullImage_assoc_value_returned_arch profiles middle
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result := by rw [fArch,fullImage_assoc_value_ax];exact mValue
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [fArch];exact congrFun mRegs .sp
  have finalCommon : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by
    rw [fArch];exact fullImage_assoc_value_resources common
  have finalMemory : final.bus.machine.arch.memory=middle.bus.machine.arch.memory := by rw [fArch];rfl
  have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [finalMemory];exact loaded i byte member
  have fWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [fArch,fullImage_assoc_value_caller_word];exact mWords offset
  have fQuiet := fullCompile_assoc_value_quiet profiles compiled common.runtimeWrites common.codeSegment mOwnQuiet
  have ready := mQuiet.toNativeReady.trans fQuiet.toNativeReady
  exact ⟨final,_,RunControl.Steps.next firstRun (RunControl.Steps.next secondRun (RunControl.Steps.refl _)),
    SectorLisp.X86.ArchitectureCore.Steps.succ firstCore (SectorLisp.X86.ArchitectureCore.Steps.succ secondCore (SectorLisp.X86.ArchitectureCore.Steps.zero _)),
    ax,sp,finalCommon,finalData,fWords,ready.queued fQuiet.queue fQuiet.cursor fQuiet.entry⟩

end SlispCompiler.Correctness
