import SlispCompiler.Correctness.FullImageGetTokenKeyboardDecisionFrameSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenOriginalKeyBytes
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Complete actual keyboard decision round with the exact original source
   keyEvents, keyRequests, normalizeEchoByte and tokenDecisionTarget.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_decision_original_frame_source_events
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
    let character := key.ascii
    let fresh := SectorLisp.X86.normalizeEchoByte key.ascii
    let requests := AssemblyReader.keyRequests fullImageReaderContext key
    let afterWorld := {world with keys:=remaining,teletype:=world.teletype++requests}
    let extra := if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 0 else
      if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤41 then 3 else 6
    ∃ next final events,lookupLabel image.labels 20=.ok next ∧ lookupLabel image.labels 22=.ok (site+40) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (18+(if character=BitVec.ofNat 8 13 then 13 else 7)+extra)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (18+(if character=BitVec.ofNat 8 13 then 13 else 7)+extra)
        before.bus.machine.arch final.bus.machine.arch world afterWorld
        (AssemblyReader.keyEvents fullImageReaderContext key) ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.tokenDecisionTarget
        (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) fresh=88
        then BitVec.ofNat 16 next else BitVec.ofNat 16 (site+40)) ∧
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
  obtain ⟨next,final,events,nextFound,finishFound,run,_,bios,ip,sp,ax,bp,dx,dl,regs,resources,token,words,keyboardOut,memoryFrame,quiet⟩ :=
    fullCompile_getToken_keyboard_decision_frame_source_events queued auxiliary world profiles haltProfile waitProfile
      compiled pre keyboard stub found entry tokenRep available high covered queue cursor oddQueued platform ready
  have byte := fullImage_getToken_key_word_byte key
  have echo := fullImage_getToken_key_echo_byte before.bus.machine.arch key
  have requests := pre.getToken_key_requests key
  rw [echo] at ip dl
  rw [requests,byte] at bios
  rw [requests] at resources keyboardOut
  rw [byte] at dx
  have originalIp : final.bus.machine.arch.ip=(if SectorLisp.X86.tokenDecisionTarget
      (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) (SectorLisp.X86.normalizeEchoByte key.ascii)=88
      then BitVec.ofNat 16 next else BitVec.ofNat 16 (site+40)) := by
    unfold SectorLisp.X86.tokenDecisionTarget
    by_cases space : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32
    · simpa [space] using ip
    · by_cases delimiter : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤41
      · simpa [space,delimiter] using ip
      · by_cases above : 41<(SectorLisp.X86.normalizeEchoByte key.ascii).toNat
        · simpa [space,delimiter,above] using ip
        · simpa [space,delimiter,above] using ip
  exact ⟨next,final,events,nextFound,finishFound,run,SectorLisp.X86.bios_execution_steps bios,bios,
    originalIp,sp,ax,bp,dx,dl,regs,resources,token,words,keyboardOut,memoryFrame,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_decision_original_frame_source_events
