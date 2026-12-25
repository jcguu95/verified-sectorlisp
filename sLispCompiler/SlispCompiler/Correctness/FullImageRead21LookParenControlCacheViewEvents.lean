import SlispCompiler.Correctness.FullImageRead21LookParenJumpCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual CMP DL41/JA77/E9, with original BP resource view and the same
token/caller/keyboard endpoint. aided by Muse Spark and Codex. -/
theorem fullCompile_read21_look_paren_control_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+29))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ next final events, lookupLabel image.labels 20=.ok next ∧ lookupLabel image.labels 22=.ok (target+40) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=3 ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if decide (41<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat)
        then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+40)) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=decide (41<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,_,actualFound,_,finishFound,_,_,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨compared,event0,run0,cpu0,core0,bios0,_,ip0,condition,regs0,memory0,segments0,pre0,token0,words0,queue0,cursor0,ready0,keyboard0⟩ :=
    fullCompile_read21_look_paren_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep platform quiet
  obtain ⟨branched,event1,run1,core1,bios1,_,ip1,regs1,memory1,segments1,flags1,pre1,token1,words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_read21_look_paren_ja_cache_view_events world profiles haltProfile waitProfile compiled pre0 keyboard0 found ip0 token0
      queue0 cursor0 platform {ready0 with inputs:=rfl}
  obtain ⟨next,final,event2,nextFound,run2,cpu2,core2,bios2,_,ip2,regs2,memory2,segments2,flags2,pre2,token2,words2,quiet2,keyboard2⟩ :=
    fullCompile_read21_look_paren_jump_cache_view_events (SectorLisp.X86.conditionHolds compared.bus.machine.arch.flags .above)
      world profiles haltProfile waitProfile compiled pre1 keyboard1 found ip1 token1 queue1 cursor1 platform {ready1 with inputs:=rfl}
  rw [condition] at ip2
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] := by
    simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append bios0 (SectorLisp.X86.bios_execution_append bios1 bios2)
  exact ⟨next,final,[event0,event1,event2],nextFound,finishFound,.next run0 (.next run1 (.next run2 (.refl _))),rfl,
    .succ core0 (.succ core1 (.succ core2 (.zero _))),bios,ip2,
    by rw [flags2,flags1];exact condition,
    regs2.trans (regs1.trans regs0),memory2.trans (memory1.trans memory0),segments2.trans (segments1.trans segments0),pre2,token2,
    by intro offset;exact (words2 offset).trans ((words1 offset).trans (words0 offset)),
    {quiet2 with inputs:=quiet2.inputs.trans (ready1.inputs.trans ready0.inputs)},keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_look_paren_control_cache_view_events
