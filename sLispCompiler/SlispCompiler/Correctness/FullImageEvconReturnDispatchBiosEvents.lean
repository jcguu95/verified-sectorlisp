import SlispCompiler.Correctness.FullImageEvconRestoreBiosEvents
import SlispCompiler.Correctness.FullImageEvconTestBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnBranchBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual POP/TEST/JE return dispatch reads the saved clauses and selects
388or402 solely from actualAX,for both TEST AF choices,withoneevent/Core/Bios witness. -/
theorem fullCompile_evcon_return_dispatch_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=397)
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
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨popped,popEvent,popRun,popCore,popBios,popIP,clauses,sp,popRegs,popCommon,popData,popWords,popQuiet⟩ :=
    fullCompile_evcon_restore_bios_events biosWorld profiles haltProfile waitProfile compiled pre data entry upper platform quiet
  have freshPop : FullImageGcRecursiveEventQuiet popped popped := {popQuiet with inputs:=rfl}
  obtain ⟨tested,testEvent,testRun,testCore,testBios,testIP,zero,testRegs,testCommon,testData,testWords,testQuiet⟩ :=
    fullCompile_evcon_test_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled popCommon popData popIP platform freshPop
  have freshTest : FullImageGcRecursiveEventQuiet tested tested := {testQuiet with inputs:=rfl}
  obtain ⟨final,branchEvent,branchRun,branchCore,branchBios,branchIP,branchRegs,common,loaded,branchWords,branchQuiet⟩ :=
    fullCompile_evcon_return_branch_bios_events biosWorld profiles haltProfile waitProfile compiled testCommon testData testIP platform freshTest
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
    (congrFun regs .sp).trans sp,fun reg notDi notSp => (congrFun regs reg).trans (popRegs reg notDi notSp),common,loaded,
    fun offset => (branchWords offset).trans ((testWords offset).trans (popWords offset)),ready.fresh branchQuiet.queue branchQuiet.cursor⟩

end SlispCompiler.Correctness
