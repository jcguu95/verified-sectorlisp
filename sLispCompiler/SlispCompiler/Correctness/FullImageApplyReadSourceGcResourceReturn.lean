/- Uniform original READ returns the result pointer and the existing DX-free GC
   resources at the SAME actual endpoint. The additional caller upper bound is
   only the internal evaluator caller's bound; original external32766 remains
   accepted by the original uniform return. Data/firmware frame duties remain open.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplySourceExecutionFirmwareReturn
import SlispCompiler.Correctness.FullImageReaderSourceHeadPointer
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullImage_apply_read_source_result_pointer
    {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read) : SectorLisp.X86.PtrInHeap output.eval.data.next value := by
  obtain ⟨first,finalState,objectEvents,objectBudget,observed,objectCertificate,outputEq,_,_,_⟩ :=
    fullImage_read_source_first_object_certificate source kind
  have initial : FullImageExecutionPre image
      (AssemblyConcrete.readerOutput (AssemblyConcrete.readerInput semantic)) before.bus.machine.arch limit reserve := by
    simpa only [AssemblyConcrete.readerOutput,AssemblyConcrete.readerInput] using pre.toExecutionPre
  have bound := fullImage_reader_source_head_pointer initial objectCertificate
  rw [outputEq];exact bound

theorem fullCompile_apply_read_source_gc_resource_return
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
    (internalCallerUpper : (before.bus.machine.arch.regs .sp).toNat+3<32768) :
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
      SectorLisp.X86.PtrInHeap output.eval.data.next value ∧
      FullImageGcPaddingPre image output final.bus.machine.arch limit reserve := by
  obtain ⟨finalState,final,events,count,finalCursor,outputEq,run,core,bios,returned,keyboardFinal,
    ip,sp,ax,dl,bp,boundary,buffer,words,quietFinal⟩ :=
    fullCompile_apply_read_source_uniform_ordinary_return auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub data
      source kind functionWord argumentWord entry recursiveReserve bufferRoom worldIdentity compatibleLimit fields platform quiet
  have stackNat : (final.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [sp];simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  have execution := returned.to_smaller_execution (show reserve≤reserve+2 by omega) (by rw [stackNat];omega)
  exact ⟨finalState,final,events,count,finalCursor,outputEq,run,core,bios,returned,keyboardFinal,
    ip,sp,ax,dl,bp,boundary,buffer,words,quietFinal,fullImage_apply_read_source_result_pointer pre source kind,
    execution.toGcPaddingPre⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_apply_read_source_result_pointer
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_gc_resource_return
