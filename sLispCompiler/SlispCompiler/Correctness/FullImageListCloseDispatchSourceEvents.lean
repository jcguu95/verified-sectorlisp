import SlispCompiler.Correctness.FullImageListBranchSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
private theorem list_dispatch_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have registers : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r
    by_cases same : r=reg
    · rw [ite_eq_left same,same]
    · rw [ite_eq_right same]
  unfold SectorLisp.X86.setReg;rw [registers]
/- Real CMP291 and queued JE293 compose without changing the actual BP or
   erasing the natural queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_list_close_dispatch_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=291)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (compared final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=2 ∧ SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      compared.bus.machine.arch=fullImageListCompared before.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.branch .equal 76) 2 (fullImageListCompared before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 then 371 else 295) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 then
        {bytes:=[],nextOffset:=371} else (fullImageShortBranchConsumed true compared.bus.machine 293).prefetch) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have view : FullImageExecutionPre image semantic
      (SectorLisp.X86.setReg before.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit reserve := by
    rw [list_dispatch_setReg_self];exact pre
  obtain ⟨compared,cmpEvent,cmpRun,cmpCpu,cmpCore,cmpBios,cmpArch,cmpIP,zero,cmpRegs,cmpMemory,cmpSegments,cmpPre,cmpToken,
    cmpWords,queue,cursor,cmpReady,cmpKeyboard⟩ :=
    fullCompile_list_compare_source_cache_view_events world profiles haltProfile waitProfile compiled view keyboard entry tokenRep platform quiet
  obtain ⟨final,jeEvent,jeRun,jeCpu,jeCore,jeBios,jeArch,jeIP,jeRegs,jeMemory,jeSegments,jeFlags,jePre,jeToken,jeWords,
    jePrefetch,jeReady,jeKeyboard⟩ :=
    fullCompile_list_branch_source_cache_view_events world profiles haltProfile waitProfile compiled cmpPre cmpKeyboard cmpIP cmpToken
      queue cursor platform {cmpReady with inputs:=rfl}
  have canonical : final.bus.machine.arch=SectorLisp.X86.execute (.branch .equal 76) 2 (fullImageListCompared before.bus.machine.arch) := by
    rw [jeArch,cmpArch]
  have ip : final.bus.machine.arch.ip=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 then 371 else 295) := by
    by_cases closing : SectorLisp.X86.readByteReg before.bus.machine.arch .al=41
    · have z := zero.mpr closing;simpa only [closing,z,Bool.false_eq_true,↓reduceIte] using jeIP
    · have z : compared.bus.machine.arch.flags.zero=false := Bool.eq_false_iff.mpr (fun h => closing (zero.mp h))
      simpa only [closing,z,Bool.false_eq_true,↓reduceIte] using jeIP
  have actualPrefetch : final.bus.machine.prefetch=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 then
      {bytes:=[],nextOffset:=371} else (fullImageShortBranchConsumed true compared.bus.machine 293).prefetch) := by
    by_cases closing : SectorLisp.X86.readByteReg before.bus.machine.arch .al=41
    · have z := zero.mpr closing;simpa only [closing,z,Bool.false_eq_true,↓reduceIte] using jePrefetch
    · have z : compared.bus.machine.arch.flags.zero=false := Bool.eq_false_iff.mpr (fun h => closing (zero.mp h))
      simpa only [closing,z,Bool.false_eq_true,↓reduceIte] using jePrefetch
  have registers := jeRegs.trans cmpRegs
  have finalBp := congrFun registers .bp
  have finalView : SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)=final.bus.machine.arch := by
    rw [←finalBp];exact list_dispatch_setReg_self _ _
  rw [finalView] at jePre
  exact ⟨compared,final,[cmpEvent,jeEvent],.next cmpRun (.next jeRun (.refl _)),rfl,
    .succ cmpCore (.succ jeCore (.zero _)),SectorLisp.X86.bios_execution_append cmpBios jeBios,
    cmpArch,canonical,ip,registers,jeMemory.trans cmpMemory,jeSegments.trans cmpSegments,jePre,jeToken,
    fun offset => (jeWords offset).trans (cmpWords offset),actualPrefetch,
    {jeReady with inputs:=jeReady.inputs.trans cmpReady.inputs},jeKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_close_dispatch_source_events
