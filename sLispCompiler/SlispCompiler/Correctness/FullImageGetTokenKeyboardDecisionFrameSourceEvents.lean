import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenKeyboardEchoSpaceFrameSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenPostEchoDelimiterSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- The complete actual keyboard/cache/echo/space/delimiter/paren decision round
   has genuine RunControl and source BIOS traces. No successful history or
   first-token restriction is an input. Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_decision_frame_source_events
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
    let fresh := BitVec.ofNat 8 ((if character=BitVec.ofNat 8 13 then (0x0e0a : Word) else
      (SectorLisp.X86.putCharRequestState (SectorLisp.X86.setReg before.bus.machine.arch .ax key.word)).regs .ax).toNat)
    let requests := AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) character
    let afterWorld := {world with keys:=remaining,teletype:=world.teletype++requests}
    let extra := if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 0 else
      if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤41 then 3 else 6
    ∃ next final events,lookupLabel image.labels 20=.ok next ∧ lookupLabel image.labels 22=.ok (site+40) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (18+(if character=BitVec.ofNat 8 13 then 13 else 7)+extra)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (18+(if character=BitVec.ofNat 8 13 then 13 else 7)+extra)
        before.bus.machine.arch final.bus.machine.arch world afterWorld
        ([.keyboard key]++requests.map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=(if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32
        then BitVec.ofNat 16 next else
          if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤41 then BitVec.ofNat 16 (site+40)
          else if 41<fresh.toNat then BitVec.ofNat 16 next else BitVec.ofNat 16 (site+40)) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=key.word ∧
      final.bus.machine.arch.regs .dx=(if character=BitVec.ofNat 8 13 then 0x0e0a else
        (SectorLisp.X86.putCharRequestState (SectorLisp.X86.setReg before.bus.machine.arch .ax key.word)).regs .ax) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=fresh ∧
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
  obtain ⟨actual,_,actualFound,_,finishFound,_,_,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨next,middle,rEvents,rFound,rRun,_,rBios,rIp,rSp,rAx,rBp,rDx,rRegs,rPre,rToken,rWords,rKeyboard,rFrame,rQuiet⟩ :=
    fullCompile_getToken_keyboard_echo_space_frame_source_events queued auxiliary world profiles haltProfile waitProfile
      compiled pre keyboard stub found entry tokenRep available high covered queue cursor oddQueued platform ready
  have oldAl : SectorLisp.X86.readByteReg middle.bus.machine.arch .al=
      SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,rAx]
    rfl
  have newDl : SectorLisp.X86.readByteReg middle.bus.machine.arch .dl=
      BitVec.ofNat 8 ((if BitVec.ofNat 8 key.word.toNat=BitVec.ofNat 8 13 then (0x0e0a : Word) else
        (SectorLisp.X86.putCharRequestState (SectorLisp.X86.setReg before.bus.machine.arch .ax key.word)).regs .ax).toNat) := by
    simp [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,rDx]
  by_cases space : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32
  · simp only [space,ite_true,Nat.add_zero] at rIp ⊢
    exact ⟨next,middle,rEvents,rFound,finishFound,rRun,SectorLisp.X86.bios_execution_steps rBios,rBios,
      rIp,rSp,rAx,rBp,rDx,newDl,rRegs,rPre,rToken,rWords,rKeyboard,rFrame,rQuiet⟩
  · simp only [space,ite_false] at rIp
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
        (SectorLisp.X86.setReg middle.bus.machine.arch .bp (middle.bus.machine.arch.regs .bp)) limit reserve := by
      rw [unchanged];exact rPre
    obtain ⟨again,final,dEvents,dNext,dFinish,dRun,_,dBios,dIp,dRegs,dMemory,dSegments,dPre,dToken,dWords,dQuiet,dKeyboard⟩ :=
      fullCompile_getToken_post_echo_delimiter_source_events afterWorld profiles haltProfile waitProfile
        compiled view rKeyboard found rIp rToken platform {rQuiet with inputs:=rfl}
    rw [oldAl] at dBios
    rw [oldAl,newDl] at dIp
    have dBp : final.bus.machine.arch.regs .bp=middle.bus.machine.arch.regs .bp := congrFun dRegs .bp
    rw [←dBp,unchanged] at dPre
    have dl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=
        SectorLisp.X86.readByteReg middle.bus.machine.arch .dl := by
      unfold SectorLisp.X86.readByteReg
      rw [dRegs]
    have bios := SectorLisp.X86.bios_execution_append rBios dBios
    simp only [List.append_nil] at bios
    simp only [space,ite_false]
    exact ⟨again,final,rEvents++dEvents,dNext,dFinish,RunControl.steps_trans rRun dRun,
      SectorLisp.X86.bios_execution_steps bios,bios,dIp,(congrFun dRegs .sp).trans rSp,
      (congrFun dRegs .ax).trans rAx,dBp.trans rBp,(congrFun dRegs .dx).trans rDx,dl.trans newDl,
      fun reg notAx notDx notBp notSp => (congrFun dRegs reg).trans (rRegs reg notAx notDx notBp notSp),
      dPre,dToken,fun offset above bound => (dWords offset).trans (rWords offset above bound),
      dKeyboard,rFrame.source_readonly dMemory dSegments,{dQuiet with inputs:=dQuiet.inputs.trans rQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_decision_frame_source_events
