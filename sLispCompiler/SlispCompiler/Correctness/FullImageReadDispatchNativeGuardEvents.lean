import SlispCompiler.Correctness.FullImageReadDispatchNativeEntryEvents
import SlispCompiler.Correctness.FullImageReaderNativeGuardCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual CMP/JE/E9 and compiler guard enter native8/12+12 in six steps.
Guard safety comes from the initial live stack word, never desired flags.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read_dispatch_native_guard_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=185)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (native final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then 8 else 12)=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=6 ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      native.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨target,compared,dispatched,native,dispatchEvents,found,dispatchRun,dispatchLength,dispatchCore,dispatchBios,
    cmpArch,dispatchArch,dispatchIP,post,patchArch,nativeIP,regs,memory,segments,nativePre,nativeToken,nativeWords,nativeQuiet,nativeKeyboard⟩ :=
    fullCompile_read_dispatch_native_entry_events world profiles haltProfile waitProfile compiled pre keyboard entry tokenRep platform quiet
  let opening := decide (SectorLisp.X86.readByteReg before.bus.machine.arch .al=40)
  have chosen : lookupLabel image.labels (if opening then 8 else 12)=.ok target := by
    simpa only [opening,decide_eq_true_eq] using found
  have nativeSafe : (SectorLisp.X86.loadWord native.bus.machine.arch .ds 0xfffc).toNat≤(native.bus.machine.arch.regs .sp).toNat := by
    simpa only [SectorLisp.X86.loadWord,memory,segments,regs] using safe
  obtain ⟨final,guardEvents,guardRun,guardLength,guardCpu,guardCore,guardBios,guardPre,guardToken,guardIP,
    guardRegs,guardSegments,guardMemory,guardWords,guardQuiet,guardKeyboard⟩ :=
    fullCompile_reader_native_guard_cache_view_events opening world profiles haltProfile waitProfile compiled nativePre nativeKeyboard
      chosen nativeIP nativeToken nativeSafe platform {nativeQuiet with inputs:=rfl}
  exact ⟨target,native,final,dispatchEvents++guardEvents,found,RunControl.steps_trans dispatchRun guardRun,
    by simp only [List.length_append,dispatchLength,guardLength],
    fullImageGcArchitectureCore_steps_trans dispatchCore guardCore,
    by simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append dispatchBios guardBios,
    nativeIP,guardIP,guardRegs.trans regs,guardMemory.trans memory,guardSegments.trans segments,guardPre,guardToken,
    fun offset => (guardWords offset).trans (nativeWords offset),
    {guardQuiet with inputs:=guardQuiet.inputs.trans nativeQuiet.inputs},guardKeyboard⟩
theorem fullCompile_read_dispatch_native_guard_bounded_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=185)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (boundary : FullImageStackBoundary before.bus.machine.arch) (covered : 15904≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (native final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then 8 else 12)=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=6 ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      native.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have lower : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := by
    simpa [SectorLisp.X86.setReg] using pre.room.lower
  have safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat := by
    change (SectorLisp.X86.loadWord before.bus.machine.arch .ds (BitVec.ofNat 16 65532)).toNat≤(before.bus.machine.arch.regs .sp).toNat
    rw [boundary]
    change 16416≤(before.bus.machine.arch.regs .sp).toNat
    omega
  exact fullCompile_read_dispatch_native_guard_events world profiles haltProfile waitProfile compiled pre keyboard entry tokenRep safe platform quiet
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_dispatch_native_guard_events

#print axioms SlispCompiler.Correctness.fullCompile_read_dispatch_native_guard_bounded_events
