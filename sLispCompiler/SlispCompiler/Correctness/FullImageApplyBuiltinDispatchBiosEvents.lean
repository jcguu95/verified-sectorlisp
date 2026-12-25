import SlispCompiler.Correctness.FullImageBuiltinLimitResolveBiosEvents
import SlispCompiler.Correctness.FullImageApplyDispatchCallerCpuEvents
import SectorLisp.X86.ResolveDispatch

/- Both symbolic intervals arise from actual Apply334/CMP251/JA254 instructions.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem fullCompile_apply_builtin_dispatch_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=334)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol<32768) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.builtinHeader2 (SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=(if 50<symbol then 329 else 256) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨events1,run1,cpu1,arch1,common1,ip1,frame1,quiet1⟩ :=
    fullCompile_apply_dispatch2_caller_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry functionWord platform quiet
  let middle := fullImageApplyDispatch2Returned auxiliary profiles before
  have atomNat : (SectorLisp.X86.encodePtr (.atom symbol)).toNat=symbol := by
    simp only [SectorLisp.X86.encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show symbol<65536 by omega)]
  have entry1 : middle.bus.machine.arch.ip=251 := by rw [ip1,atomNat,if_pos bounded]
  have data1 : DataBytesLoaded image middle.bus.machine.arch := by
    intro i byte member;rw [frame1.memory];exact data i byte member
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,ip2,common2,data2,words2,quiet2⟩ :=
    fullCompile_builtin_limit_resolve_bios_events world profiles haltProfile waitProfile compiled common1 data1 entry1
      platform {quiet1 with inputs:=rfl}
  have word1 : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun frame1.registers .ax).trans functionWord
  have actualIP : final.bus.machine.arch.ip=if 50<symbol then 329 else 256 := by
    rw [arch2]
    by_cases above : 50<symbol
    · rw [if_pos above];exact (SectorLisp.X86.resolve_builtin_dispatch_ips word1 above bounded entry1).2
    · rw [if_neg above];exact (SectorLisp.X86.builtin_header_ips word1 (by omega) entry1).2.1
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans cpu1 cpu2
  have finalFrame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [arch2]
    exact SectorLisp.X86.builtin_control_frame_trans frame1 (SectorLisp.X86.resolve_builtin_control_frame _)
  have words (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [frame1.memory,frame1.segments]
  exact ⟨final,_,RunControl.steps_trans run1 run2,cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,by rw [arch2,arch1],actualIP,common2,data2,finalFrame,
    fun offset => (words2 offset).trans (words offset),{quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}⟩
end SlispCompiler.Correctness
