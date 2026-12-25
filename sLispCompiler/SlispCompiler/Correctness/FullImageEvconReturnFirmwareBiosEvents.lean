import SlispCompiler.Correctness.FullImageEvconReturnReadonlyFirmwareBiosEvents
/- Actual predicate POP/TEST/JE dispatch and NIL CDR continuation preserve
complete RAM and loaded firmware. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullCompile_evcon_return_dispatch_firmware_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=397)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .ax=0 then 388 else 402) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.di → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  obtain ⟨popped,popEvent,popRun,popCore,popBios,popIP,clauses,sp,popRegs,popCommon,popWords,popQuiet,popMemory,popStub⟩ :=
    fullCompile_evcon_restore_firmware_bios_events biosWorld profiles haltProfile waitProfile compiled pre stub entry upper platform quiet
  have freshPop : FullImageGcRecursiveEventQuiet popped popped := {popQuiet with inputs:=rfl}
  obtain ⟨tested,testEvent,testRun,testCore,testBios,testIP,zero,testRegs,testCommon,testWords,testQuiet,testMemory,testStub⟩ :=
    fullCompile_evcon_test_firmware_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled popCommon popStub popIP platform freshPop
  have freshTest : FullImageGcRecursiveEventQuiet tested tested := {testQuiet with inputs:=rfl}
  obtain ⟨final,branchEvent,branchRun,branchCore,branchBios,branchIP,branchRegs,common,branchWords,branchQuiet,branchMemory,branchStub⟩ :=
    fullCompile_evcon_return_branch_firmware_bios_events biosWorld profiles haltProfile waitProfile compiled testCommon testStub testIP platform freshTest
  have ax : popped.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax := popRegs .ax (by decide) (by decide)
  have finalIP : final.bus.machine.arch.ip=(if before.bus.machine.arch.regs .ax=0 then 388 else 402) := by
    rw [branchIP]
    have iff : tested.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .ax=0 := by rw [←ax];exact zero
    by_cases nil : before.bus.machine.arch.regs .ax=0
    · rw [iff.mpr nil];simp [nil]
    · have z : tested.bus.machine.arch.flags.zero=false := by cases h : tested.bus.machine.arch.flags.zero <;> simp_all
      rw [z];simp;exact nil
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ popCore (.succ testCore (.succ branchCore (.zero _)))
  have appended := SectorLisp.X86.bios_execution_append popBios (SectorLisp.X86.bios_execution_append testBios branchBios)
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  have regs : final.bus.machine.arch.regs=popped.bus.machine.arch.regs := branchRegs.trans testRegs
  have ready := popQuiet.toNativeReady.trans (testQuiet.toNativeReady.trans branchQuiet.toNativeReady)
  exact ⟨final,_,.next popRun (.next testRun (.next branchRun (.refl _))),core,bios,finalIP,(congrFun regs .di).trans clauses,
    (congrFun regs .sp).trans sp,fun reg notDi notSp => (congrFun regs reg).trans (popRegs reg notDi notSp),common,
    fun offset => (branchWords offset).trans ((testWords offset).trans (popWords offset)),ready.fresh branchQuiet.queue branchQuiet.cursor,branchMemory.trans (testMemory.trans popMemory),branchStub⟩


theorem fullCompile_evcon_return_skip_firmware_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {localEnvironment clauses clause rest : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=397)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (nil : before.bus.machine.arch.regs .ax=0)
    (saved : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clauses)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=390 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr rest ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next rest ∧
      final.bus.machine.arch.regs .ax=0 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  obtain ⟨dispatched,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchIP,dispatchDI,dispatchSP,dispatchRegs,
    dispatchCommon,dispatchWords,dispatchQuiet,dispatchMemory,dispatchStub⟩ :=
    fullCompile_evcon_return_dispatch_firmware_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre stub entry upper platform quiet
  have skipIP : dispatched.bus.machine.arch.ip=388 := by rw [dispatchIP];simp [nil]
  have clausesWord : dispatched.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses := dispatchDI.trans saved
  obtain ⟨final,skipEvent,skipRun,skipCore,skipBios,finalIP,restWord,restBound,skipRegs,common,skipWords,skipQuiet,skipMemory,skipStub⟩ :=
    fullCompile_evcon_skip_firmware_bios_events biosWorld profiles haltProfile waitProfile compiled dispatchCommon dispatchStub skipIP cell clausesWord
      platform {dispatchQuiet with inputs:=rfl}
  have appended := SectorLisp.X86.bios_execution_append dispatchBios skipBios
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  have ready := dispatchQuiet.toNativeReady.trans skipQuiet.toNativeReady
  exact ⟨final,_,RunControl.steps_trans dispatchRun (.next skipRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans dispatchCore (.succ skipCore (.zero _)),bios,finalIP,restWord,restBound,
    (skipRegs .ax (by decide)).trans ((dispatchRegs .ax (by decide) (by decide)).trans nil),
    (skipRegs .sp (by decide)).trans dispatchSP,
    (skipRegs .si (by decide)).trans (dispatchRegs .si (by decide) (by decide)),common,
    fun offset => (skipWords offset).trans (dispatchWords offset),ready.fresh skipQuiet.queue skipQuiet.cursor,skipMemory.trans dispatchMemory,skipStub⟩

end SlispCompiler.Correctness
