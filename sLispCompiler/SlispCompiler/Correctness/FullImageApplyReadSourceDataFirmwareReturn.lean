/- Complete arbitrary finite READ334 return retains original compiler data and
   loaded firmware at its SAME actual endpoint. The additional footprint is a
   pure compiler/source invariant, not a machine success or byte-frame oracle.
   External32766/returned32768 remain admitted. Internal evaluator return then
   supplies the complete DX-free execution/firmware/caller contract and GC padding.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderReturnedDataFrame
import SlispCompiler.Correctness.FullImageApplyReadSourceGcResourceReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_apply_read_source_data_firmware_return
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {keyboardCursor : Word}
    {localEnvironment arguments value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (recursiveReserve : 15904+sourceReserve≤reserve)
    (bufferRoom : 32768+4*output.eval.data.next+semantic.eval.world.keys.length+1≤65528)
    (worldIdentity : world=semantic.eval.world)
    (compatibleLimit : limit≤image.layout.symbolLimit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (footprint : FullImageReaderRetainedDataFootprint image semantic) :
    ∃ (finalState : AssemblyReader.ReaderState) (final : InputControl.State Memory)
      (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      output=AssemblyConcrete.readerOutput finalState ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world output.eval.world observations ∧
      FullImageReturnedExecutionPre image output final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=finalState.pending ∧
      final.bus.machine.arch.regs .bp=output.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  obtain ⟨finalState,final,events,count,finalCursor,outputEq,run,core,bios,returned,keyboardFinal,
    ip,sp,ax,dl,bp,boundary,buffer,words,quietFinal⟩ :=
    fullCompile_apply_read_source_uniform_ordinary_return auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub data
      source kind functionWord argumentWord entry recursiveReserve bufferRoom worldIdentity compatibleLimit fields platform quiet
  obtain ⟨_,records,_,heap,_⟩ := fullImage_read_source_retained_state source kind
  have retained := reader_returned_retained_data pre.toExecutionPre returned records heap boundary buffer footprint data
  exact ⟨finalState,final,events,count,finalCursor,outputEq,run,core,bios,returned,keyboardFinal,
    ip,sp,ax,dl,bp,boundary,buffer,words,quietFinal,retained,keyboardFinal.stub⟩

theorem fullCompile_apply_read_source_execution_firmware_return
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {keyboardCursor : Word}
    {localEnvironment arguments value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (recursiveReserve : 15904+sourceReserve≤reserve)
    (bufferRoom : 32768+4*output.eval.data.next+semantic.eval.world.keys.length+1≤65528)
    (worldIdentity : world=semantic.eval.world)
    (compatibleLimit : limit≤image.layout.symbolLimit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (footprint : FullImageReaderRetainedDataFootprint image semantic)
    (internalCallerUpper : (before.bus.machine.arch.regs .sp).toNat+3<32768) :
    ∃ (final : InputControl.State Memory) (count : Nat) (events : List RunControl.Event) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world output.eval.world observations ∧
      FullImageApplySourceExecutionFirmwareReturn image output before final limit reserve value ∧
      FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor ∧
      FullImageGcPaddingPre image output final.bus.machine.arch limit reserve := by
  obtain ⟨finalState,final,events,count,finalCursor,outputEq,run,core,bios,returned,keyboardFinal,
    ip,sp,ax,dl,bp,boundary,buffer,words,quietFinal,retained,firmware⟩ :=
    fullCompile_apply_read_source_data_firmware_return auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub data
      source kind functionWord argumentWord entry recursiveReserve bufferRoom worldIdentity compatibleLimit fields platform quiet footprint
  have stackNat : (final.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [sp];simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  have execution := returned.to_smaller_execution (show reserve≤reserve+2 by omega) (by rw [stackNat];omega)
  exact ⟨final,count,events,finalCursor,run,core,bios,
    ⟨ax,fullImage_apply_read_source_result_pointer pre source kind,ip,sp,execution,retained,words,quietFinal,firmware⟩,
    keyboardFinal,execution.toGcPaddingPre⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_data_firmware_return
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_execution_firmware_return
