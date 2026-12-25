import SlispCompiler.Correctness.FullImageBuiltinFirstBranchBiosEvents
import SlispCompiler.Correctness.FullImageApplyBuiltinDispatchBiosEvents

/- Real low builtin header and Apply ingress with current argument fields and exact source resources.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem fullCompile_builtin_low_header_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve : Nat} {localEnvironment arguments first rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol≤50) (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=251)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.builtinHeader4 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if symbol=50 then 367 else 260) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,arch1,ip1,common1,data1,words1,quiet1⟩ :=
    fullCompile_builtin_limit_resolve_bios_events world profiles haltProfile waitProfile compiled pre data entry platform quiet
  have frame1 : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch middle.bus.machine.arch := by
    rw [arch1];exact SectorLisp.X86.resolve_builtin_control_frame _
  have entry1 : middle.bus.machine.arch.ip=256 := by
    rw [arch1];exact (SectorLisp.X86.builtin_header_ips functionWord bounded entry).2.1
  have argumentWord1 : middle.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments :=
    (congrFun frame1.registers .si).trans argumentWord
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,ip2,firstWord,firstBound,flags2,common2,data2,words2,quiet2⟩ :=
    fullCompile_builtin_first_branch_bios_events world profiles haltProfile waitProfile compiled common1 data1 cell
      argumentWord1 entry1 platform {quiet1 with inputs:=rfl}
  have arch : final.bus.machine.arch=SectorLisp.X86.builtinHeader4 before.bus.machine.arch := by
    rw [arch2,arch1];rfl
  have finalIP : final.bus.machine.arch.ip=if symbol=50 then 367 else 260 := by
    rw [arch];exact (SectorLisp.X86.builtin_header_ips functionWord bounded entry).2.2.2
  have frame : SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact SectorLisp.X86.builtin_header_frame _
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  exact ⟨final,_,RunControl.steps_trans run1 run2,cpu,fullImageGcArchitectureCore_steps_trans core1 core2,
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,finalIP,firstWord,firstBound,frame,common2,data2,
    fun offset => (words2 offset).trans (words1 offset),{quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}⟩

/-- Every low source symbol, including noncanonical READ/PRINT/NIL tags,
executes the unconditional current first-argument read after real Apply334.
No current DI value, selected header/branch or intermediate queue is assumed. -/
theorem fullCompile_apply_low_builtin_header_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve : Nat} {localEnvironment arguments first rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol≤50) (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.builtinHeader4 (SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=(if symbol=50 then 367 else 260) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨events1,run1,cpu1,arch1,common1,ip1,frame1,quiet1⟩ :=
    fullCompile_apply_dispatch2_caller_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry functionWord platform quiet
  let middle := fullImageApplyDispatch2Returned auxiliary profiles before
  have atomNat : (SectorLisp.X86.encodePtr (.atom symbol)).toNat=symbol := by
    simp only [SectorLisp.X86.encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show symbol<65536 by omega)]
  have entry1 : middle.bus.machine.arch.ip=251 := by rw [ip1,atomNat,if_pos (show symbol<32768 by omega)]
  have data1 : DataBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [frame1.memory];exact data i byte member
  have functionWord1 : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) :=
    (congrFun frame1.registers .ax).trans functionWord
  have argumentWord1 : middle.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments :=
    (congrFun frame1.registers .si).trans argumentWord
  obtain ⟨final,events2,run2,cpu2,core2,bios2,arch2,ip2,firstWord,firstBound,frame2,common2,data2,words2,quiet2⟩ :=
    fullCompile_builtin_low_header_bios_events world profiles haltProfile waitProfile compiled common1 data1 cell
      functionWord1 bounded argumentWord1 entry1 platform {quiet1 with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 6 before.bus.machine.arch final.bus.machine.arch := fullImageConsCpu_steps_trans cpu1 cpu2
  have frame : SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch :=
    ⟨frame2.memory.trans frame1.memory,frame2.segments.trans frame1.segments,
      fun reg apart => (frame2.registers reg apart).trans (congrFun frame1.registers reg),
      frame2.direction.trans frame1.direction,frame2.interrupt.trans frame1.interrupt,frame2.trap.trans frame1.trap⟩
  have words (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [frame1.memory,frame1.segments]
  exact ⟨final,_,RunControl.steps_trans run1 run2,cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,by rw [arch2,arch1],ip2,firstWord,firstBound,frame,common2,data2,
    fun offset => (words2 offset).trans (words offset),{quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs}⟩
end SlispCompiler.Correctness
