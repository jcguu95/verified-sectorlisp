import SlispCompiler.Correctness.FullImageRead21DelimiterJumpCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real compiler delimiter JBE/E9, exact original BP resources and quiet
control endpoint in both arms. aided by Muse Spark and Codex. -/
theorem fullCompile_read21_delimiter_branch_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+21))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queueIn : before.bus.machine.prefetch.bytes=(if (target+19)%2=0 then [] else [0x76]))
    (cursorIn : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+21+(if (target+19)%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events, lookupLabel image.labels 22=.ok (target+40) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=2 ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .belowOrEqual
        then BitVec.ofNat 16 (target+40) else BitVec.ofNat 16 (target+29)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,_,actualFound,_,finishFound,_,_,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨middle,event1,run1,core1,bios1,_,ip1,regs1,memory1,segments1,flags1,pre1,token1,words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_read21_delimiter_jbe_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep
      queueIn cursorIn platform ready
  obtain ⟨_,final,event2,_,run2,cpu2,core2,bios2,_,ip2,regs2,memory2,segments2,flags2,pre2,token2,words2,quiet2,keyboard2⟩ :=
    fullCompile_read21_delimiter_jump_cache_view_events (SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .belowOrEqual)
      world profiles haltProfile waitProfile compiled pre1 keyboard1 found ip1 token1 queue1 cursor1 platform {ready1 with inputs:=rfl}
  exact ⟨final,[event1,event2],finishFound,.next run1 (.next run2 (.refl _)),rfl,
    .succ core1 (.succ core2 (.zero _)),by simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append bios1 bios2,
    ip2,regs2.trans regs1,memory2.trans memory1,segments2.trans segments1,flags2.trans flags1,pre2,token2,
    by intro offset;exact (words2 offset).trans (words1 offset),{quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_delimiter_branch_cache_view_events
