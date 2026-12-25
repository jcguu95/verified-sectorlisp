import SlispCompiler.Correctness.FullImageRead21PostSpaceJumpCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- The actual post-echo CMP/JBE/E9 selects loop20 or the parenthesis
   decision, preserving the natural queue and caller. Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_post_echo_space_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+9))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ next final events,lookupLabel image.labels 20=.ok next ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if (SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤32
        then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+19)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨comp,cEvent,cRun,_,_,cBios,_,cIp,cBelow,cRegs,cMemory,cSegments,cPre,cToken,cWords,cQueue,cCursor,cReady,cKeyboard⟩ :=
    fullCompile_read21_post_space_cache_view_events world profiles haltProfile waitProfile
      compiled pre keyboard found entry tokenRep platform quiet
  obtain ⟨branch,bEvent,bRun,_,bBios,_,bIp,bRegs,bMemory,bSegments,_,bPre,bToken,bWords,bQueue,bCursor,bReady,bKeyboard⟩ :=
    fullCompile_read21_post_space_jbe_cache_view_events world profiles haltProfile waitProfile
      compiled cPre cKeyboard found cIp cToken cQueue cCursor platform {cReady with inputs:=rfl}
  obtain ⟨next,final,jEvent,jFound,jRun,_,_,jBios,_,jIp,jRegs,jMemory,jSegments,_,jPre,jToken,jWords,jQuiet,jKeyboard⟩ :=
    fullCompile_read21_post_space_jump_cache_view_events
      (SectorLisp.X86.conditionHolds comp.bus.machine.arch.flags .belowOrEqual)
      world profiles haltProfile waitProfile compiled bPre bKeyboard found bIp bToken bQueue bCursor
      platform {bReady with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append cBios bBios) jBios
  simp only [List.append_nil] at bios
  refine ⟨next,final,[cEvent,bEvent,jEvent],jFound,.next cRun (.next bRun (.next jRun (.refl _))),
    SectorLisp.X86.bios_execution_steps bios,bios,?_,(jRegs.trans bRegs).trans cRegs,
    (jMemory.trans bMemory).trans cMemory,(jSegments.trans bSegments).trans cSegments,
    jPre,jToken,fun offset => ((jWords offset).trans (bWords offset)).trans (cWords offset),
    {jQuiet with inputs:=(jQuiet.inputs.trans bReady.inputs).trans cReady.inputs},jKeyboard⟩
  simpa only [cBelow,decide_eq_true_eq] using jIp
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_post_echo_space_source_events
