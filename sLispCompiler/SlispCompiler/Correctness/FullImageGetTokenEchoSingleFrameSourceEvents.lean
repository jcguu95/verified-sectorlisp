import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenEchoRequestFrameSourceEvents
import SlispCompiler.Correctness.FullImagePutCharReturnCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Complete non-CR echo with any represented token and original BP view.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_echo_single_frame_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve scratch : Nat} {cache keyboardCursor : Word}
    {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (high : 32768≤scratch) (covered : 6≤reserve) (entry : before.bus.machine.arch.ip=149)
    (notCr : SectorLisp.X86.readByteReg before.bus.machine.arch .al≠13)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
        [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .dx=(SectorLisp.X86.putCharRequestState before.bus.machine.arch).regs .ax ∧
      (∀ reg,reg≠.ax → reg≠.dx → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]} keyboardCursor ∧
      FullImageEchoMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨serviced,sEvents,sRun,_,sBios,sIp,sAl,sAx,sRegs,sPre,sToken,sWords,sKeyboard,sFrame,sQuiet⟩ :=
    fullCompile_getToken_echo_request_frame_source_events queued world profiles haltProfile waitProfile compiled pre keyboard tokenRep high covered entry
      queue cursor platform ready
  have sp : serviced.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := sRegs .sp (by decide)
  let after := {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
  obtain ⟨final,rEvents,rRun,_,_,_,rBios,_,rIp,rSp,rAx,rDx,rRegs,rMemory,rSegments,rPre,rWords,rQuiet⟩ :=
    fullCompile_put_char_return_cache_view_events after profiles haltProfile waitProfile compiled sPre sIp
      (by rw [sAl];exact notCr) (by rw [sp];exact upper) platform {sQuiet with inputs:=rfl}
  have combined := SectorLisp.X86.bios_execution_append sBios rBios
  simp only [List.append_nil] at combined
  have finalToken : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨sToken.bound,sToken.nonzero,?_⟩
    intro i inside;rw [rMemory,rSegments];exact sToken.bytes i inside
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [rIp,sp];exact sWords _ (Nat.le_refl _) (by omega)
  have memoryFrame := sFrame.source_readonly rMemory rSegments
  exact ⟨final,sEvents++rEvents,RunControl.steps_trans sRun rRun,SectorLisp.X86.bios_execution_steps combined,combined,ip,
    by rw [rSp,sp],rAx.trans (sRegs .dx (by decide)),rDx.trans sAx,
    fun reg ax dx sp => (rRegs reg ax dx sp).trans (sRegs reg ax),rPre,finalToken,
    fun offset above bound => (rWords offset).trans (sWords offset above bound),
    sKeyboard.memory_frame rMemory,memoryFrame,{rQuiet with inputs:=rQuiet.inputs.trans sQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_echo_single_frame_source_events
