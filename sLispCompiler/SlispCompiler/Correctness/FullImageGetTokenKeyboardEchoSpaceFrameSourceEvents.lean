import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenKeyboardEchoFrameSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenPostEchoSpaceSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual keyboard/echo/space decision round, with original source resources
   and no successful-history premise. Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_echo_space_frame_source_events
    (queued auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 21=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (available : world.keys=key::remaining) (high : 32768≤scratch) (covered : 12≤reserve)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    let character := BitVec.ofNat 8 key.word.toNat
    let requests := AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) character
    let afterWorld := {world with keys:=remaining,teletype:=world.teletype++requests}
    ∃ next final events,lookupLabel image.labels 20=.ok next ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (18+(if character=BitVec.ofNat 8 13 then 13 else 7))
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (18+(if character=BitVec.ofNat 8 13 then 13 else 7))
        before.bus.machine.arch final.bus.machine.arch world afterWorld
        ([.keyboard key]++requests.map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=(if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32
        then BitVec.ofNat 16 next else BitVec.ofNat 16 (site+19)) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=key.word ∧
      final.bus.machine.arch.regs .dx=(if character=BitVec.ofNat 8 13 then 0x0e0a else
        (SectorLisp.X86.putCharRequestState (SectorLisp.X86.setReg before.bus.machine.arch .ax key.word)).regs .ax) ∧
      (∀ reg,reg≠.ax → reg≠.dx → reg≠.bp → reg≠.sp →
        final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image
        {semantic with eval:={semantic.eval with cache:=key.word,world:=afterWorld}}
        final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld (keyboardCursor+2) ∧
      FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  dsimp only
  obtain ⟨returned,rEvents,rRun,_,rBios,rIp,rSp,rAx,rBp,rDx,rRegs,rPre,rToken,rWords,rKeyboard,rFrame,rQuiet⟩ :=
    fullCompile_getToken_keyboard_echo_frame_source_events queued auxiliary world profiles haltProfile waitProfile
      compiled pre keyboard stub found entry tokenRep available high covered queue cursor oddQueued platform ready
  have unchanged (machine : SectorLisp.X86.State) :
      SectorLisp.X86.setReg machine .bp (machine.regs .bp)=machine := by
    have registers : (fun reg : SectorLisp.X86.Reg => if reg=.bp then machine.regs .bp else machine.regs reg)=machine.regs := by
      funext reg
      by_cases same : reg=.bp
      · rw [ite_eq_left same,same]
      · rw [ite_eq_right same]
    unfold SectorLisp.X86.setReg
    rw [registers]
  let afterWorld : SectorLisp.X86.BiosWorld :=
    {world with keys:=remaining,teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (BitVec.ofNat 8 key.word.toNat)}
  let semanticOut : AssemblyConcrete.RuntimeEvalState :=
    {semantic with eval:={semantic.eval with cache:=key.word,world:=afterWorld}}
  have view : FullImageExecutionPre image semanticOut
      (SectorLisp.X86.setReg returned.bus.machine.arch .bp (returned.bus.machine.arch.regs .bp)) limit reserve := by
    rw [unchanged];exact rPre
  obtain ⟨next,final,pEvents,pFound,pRun,_,pBios,pIp,pRegs,pMemory,pSegments,pPre,pToken,pWords,pQuiet,pKeyboard⟩ :=
    fullCompile_getToken_post_echo_space_source_events
      afterWorld
      profiles haltProfile waitProfile compiled view rKeyboard found rIp rToken platform {rQuiet with inputs:=rfl}
  have pending : SectorLisp.X86.readByteReg returned.bus.machine.arch .al=
      SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,rAx]
    rfl
  rw [pending] at pIp
  have pBp : final.bus.machine.arch.regs .bp=returned.bus.machine.arch.regs .bp := congrFun pRegs .bp
  rw [←pBp,unchanged] at pPre
  have combined := SectorLisp.X86.bios_execution_append rBios pBios
  simp only [List.append_nil] at combined
  have count : 15+(if BitVec.ofNat 8 key.word.toNat=BitVec.ofNat 8 13 then 13 else 7)+3=
      18+(if BitVec.ofNat 8 key.word.toNat=BitVec.ofNat 8 13 then 13 else 7) := by omega
  rw [count] at combined
  exact ⟨next,final,rEvents++pEvents,pFound,RunControl.steps_trans rRun pRun,
    SectorLisp.X86.bios_execution_steps combined,combined,pIp,(congrFun pRegs .sp).trans rSp,
    (congrFun pRegs .ax).trans rAx,pBp.trans rBp,(congrFun pRegs .dx).trans rDx,
    fun reg notAx notDx notBp notSp => (congrFun pRegs reg).trans (rRegs reg notAx notDx notBp notSp),
    pPre,pToken,fun offset above bound => (pWords offset).trans (rWords offset above bound),
    pKeyboard,rFrame.source_readonly pMemory pSegments,{pQuiet with inputs:=pQuiet.inputs.trans rQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_echo_space_frame_source_events
