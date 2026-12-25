import SlispCompiler.Correctness.FullImageListJoinSourceEvents
import SlispCompiler.Correctness.FullImageListConsPopSourceEvents
import SlispCompiler.Correctness.FullImageConsLivePatchSourceEvents
import SlispCompiler.Correctness.FullImageOrdinaryQuietRebase
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 400000
set_option maxRecDepth 262144
/- The same ordinary302 EB/239 actual head POP/240 live E9 enters native6.
No DataBytesLoaded or DX role; no assumed callee execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_list_cons_preparation_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=302)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 6=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨joinEvent,joinRun,joinCpu,joinCore,joinBios,joinIp,joinRegs,joinMemory,joinSegments,joinFlags,joinPre,joinKeyboard,joinWords,joinQuiet⟩ :=
    fullCompile_list_join_source_events world profiles haltProfile waitProfile compiled pre keyboard entry platform quiet
  generalize joinedEq : fullImageListJoinReturned (Decode.signedByte 0xbf) profiles before=joined at joinRun joinCore joinBios joinIp joinRegs joinMemory joinSegments joinFlags joinPre joinKeyboard joinWords joinQuiet
  obtain ⟨popEvent,popRun,popCore,popBios,popPre,popWords,popQuiet⟩ :=
    fullCompile_list_cons_pop_source_events world profiles haltProfile waitProfile compiled joinPre joinIp
      (by rw [congrFun joinRegs .sp];exact upper) platform joinQuiet.rebase
  generalize poppedEq : fullImageFreshPopDiReturned profiles joined=popped at popRun popCore popBios popPre popWords popQuiet
  have popArch : popped.bus.machine.arch=SectorLisp.X86.execute (.pop .di) 1 joined.bus.machine.arch := by
    rw [←poppedEq];rfl
  have popMemory : popped.bus.machine.arch.memory=joined.bus.machine.arch.memory := by rw [popArch];rfl
  have popSegments : popped.bus.machine.arch.segments=joined.bus.machine.arch.segments := by rw [popArch];rfl
  have popFlags : popped.bus.machine.arch.flags=joined.bus.machine.arch.flags := by rw [popArch];rfl
  have popKeyboard : FullImageKeyboardEnvironment popped.bus.machine.arch world keyboardCursor := joinKeyboard.memory_frame popMemory
  have popIp : popped.bus.machine.arch.ip=240 := by rw [popArch];change joined.bus.machine.arch.ip+1=240;rw [joinIp];rfl
  obtain ⟨target,final,patchEvent,found,patchRun,patchCpu,patchCore,patchBios,patchArch,patchIp,patchRegs,patchMemory,
    patchSegments,patchFlags,finalPre,finalKeyboard,patchWords,patchQuiet⟩ :=
    fullCompile_cons_live_patch_source_events world profiles haltProfile waitProfile compiled popPre popKeyboard popIp
      platform popQuiet.rebase
  have popSp : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [popArch]
    change joined.bus.machine.arch.regs .sp+2=_;rw [congrFun joinRegs .sp]
  have popDi : popped.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [popArch]
    change SectorLisp.X86.loadWord joined.bus.machine.arch .ss (joined.bus.machine.arch.regs .sp)=_
    rw [congrFun joinRegs .sp]
    exact joinWords _
  have popRegs (reg : SectorLisp.X86.Reg) (notSp : reg≠.sp) (notDi : reg≠.di) :
      popped.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [popArch]
    change (SectorLisp.X86.execute (.pop .di) 1 joined.bus.machine.arch).regs reg=_
    simp only [SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notSp,notDi,ite_false]
    exact congrFun joinRegs reg
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append joinBios popBios) patchBios
  simp only [List.append_nil] at bios
  have words (offset : Word) := (patchWords offset).trans ((popWords offset).trans (joinWords offset))
  exact ⟨target,final,[joinEvent,popEvent,patchEvent],found,
    RunControl.Steps.next joinRun (RunControl.Steps.next popRun (RunControl.Steps.next patchRun (RunControl.Steps.refl _))),
    SectorLisp.X86.ArchitectureCore.Steps.succ joinCore (SectorLisp.X86.ArchitectureCore.Steps.succ popCore
      (SectorLisp.X86.ArchitectureCore.Steps.succ patchCore (.zero _))),bios,finalPre,finalKeyboard,patchIp,
    (congrFun patchRegs .sp).trans popSp,(congrFun patchRegs .ax).trans (popRegs .ax (by decide) (by decide)),
    (congrFun patchRegs .di).trans popDi,patchMemory.trans (popMemory.trans joinMemory),patchSegments.trans (popSegments.trans joinSegments),patchFlags.trans (popFlags.trans joinFlags),
    by intro reg notSp notDi;exact (congrFun patchRegs reg).trans (popRegs reg notSp notDi),words,
    {patchQuiet with inputs:=patchQuiet.inputs.trans (popQuiet.inputs.trans joinQuiet.inputs)}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_cons_preparation_source_events
