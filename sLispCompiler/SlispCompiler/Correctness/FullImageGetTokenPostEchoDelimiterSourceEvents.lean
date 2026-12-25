import SlispCompiler.Correctness.FullImageRead21DelimiterCacheViewEvents
import SlispCompiler.Correctness.FullImageRead21DelimiterBranchCacheViewEvents
import SlispCompiler.Correctness.FullImageRead21LookParenControlCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Original CMP AL41/JBE/E9 and, when needed, CMP DL41/JA/E9
   construct the actual loop20 or finish22 endpoint for any token prefix.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_post_echo_delimiter_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 21=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+19))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ next final events,lookupLabel image.labels 20=.ok next ∧ lookupLabel image.labels 22=.ok (target+40) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps
        (if (SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤41 then 3 else 6)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution
        (if (SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤41 then 3 else 6)
        before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if (SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤41
        then BitVec.ofNat 16 (target+40) else
          if 41<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat
          then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+40)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,nextFound,_,_,_,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨comp,cEvent,cRun,_,_,cBios,_,cIp,cBelow,cRegs,cMemory,cSegments,cPre,cToken,cWords,cQueue,cCursor,cReady,cKeyboard⟩ :=
    fullCompile_read21_delimiter_cache_view_events world profiles haltProfile waitProfile
      compiled pre keyboard found entry tokenRep platform quiet
  obtain ⟨branch,bEvents,bFound,bRun,_,_,bBios,bIp,bRegs,bMemory,bSegments,_,bPre,bToken,bWords,bQuiet,bKeyboard⟩ :=
    fullCompile_read21_delimiter_branch_cache_view_events world profiles haltProfile waitProfile
      compiled cPre cKeyboard found cIp cToken cQueue cCursor platform {cReady with inputs:=rfl}
  have first := SectorLisp.X86.bios_execution_append cBios bBios
  simp only [List.append_nil] at first
  rw [cBelow] at bIp
  simp only [decide_eq_true_eq] at bIp
  by_cases finish : (SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤41
  · simp only [finish,ite_true] at bIp ⊢
    exact ⟨next,branch,cEvent::bEvents,nextFound,bFound,.next cRun bRun,
      SectorLisp.X86.bios_execution_steps first,first,bIp,bRegs.trans cRegs,
      bMemory.trans cMemory,bSegments.trans cSegments,bPre,bToken,
      fun offset => (bWords offset).trans (cWords offset),
      {bQuiet with inputs:=bQuiet.inputs.trans cReady.inputs},bKeyboard⟩
  · have branchIp : branch.bus.machine.arch.ip=BitVec.ofNat 16 (target+29) := by
      simpa only [finish,ite_false] using bIp
    obtain ⟨again,final,pEvents,pNext,pFinish,pRun,_,_,pBios,pIp,_,pRegs,pMemory,pSegments,pPre,pToken,pWords,pQuiet,pKeyboard⟩ :=
      fullCompile_read21_look_paren_control_cache_view_events world profiles haltProfile waitProfile
        compiled bPre bKeyboard found branchIp bToken platform {bQuiet with inputs:=rfl}
    have dl : SectorLisp.X86.readByteReg branch.bus.machine.arch .dl=
        SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
      unfold SectorLisp.X86.readByteReg
      rw [bRegs,cRegs]
    rw [dl] at pIp
    simp only [decide_eq_true_eq] at pIp
    have bios := SectorLisp.X86.bios_execution_append first pBios
    simp only [List.append_nil] at bios
    simp only [finish,ite_false]
    exact ⟨again,final,(cEvent::bEvents)++pEvents,pNext,pFinish,
      RunControl.steps_trans (.next cRun bRun) pRun,SectorLisp.X86.bios_execution_steps bios,bios,pIp,
      (pRegs.trans bRegs).trans cRegs,(pMemory.trans bMemory).trans cMemory,
      (pSegments.trans bSegments).trans cSegments,pPre,pToken,
      fun offset => ((pWords offset).trans (bWords offset)).trans (cWords offset),
      {pQuiet with inputs:=(pQuiet.inputs.trans bQuiet.inputs).trans cReady.inputs},pKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_post_echo_delimiter_source_events
