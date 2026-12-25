import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenKeyboardEchoEntryFrameSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenEchoFrameSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenCacheWorldResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- A complete keyboard/cache/E8/echo round for any represented token prefix.
   The echo caller bounds follow from the original reserve; no execution
   history is assumed. Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_echo_frame_source_events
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
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (15+(if character=BitVec.ofNat 8 13 then 13 else 7))
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (15+(if character=BitVec.ofNat 8 13 then 13 else 7))
        before.bus.machine.arch final.bus.machine.arch world afterWorld
        ([.keyboard key]++requests.map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+9) ∧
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
  obtain ⟨called,cEvents,cRun,_,cBios,cIp,cAx,cBp,cSp,cSaved,cRegs,cPre,cToken,cWords,cKeyboard,cFrame,cQuiet⟩ :=
    fullCompile_getToken_keyboard_echo_entry_frame_source_events queued auxiliary world profiles haltProfile waitProfile
      (childReserve:=reserve-2) compiled pre keyboard stub found entry tokenRep available high covered
      (by omega) queue cursor oddQueued platform ready
  have calledSp : (called.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [cSp]
    exact SectorLisp.X86.word_decrement_toNat _ 2 (by have lower:=pre.room.lower;omega)
  have upper : (called.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [calledSp];have originalUpper:=pre.room.upper;have lower:=pre.room.lower;omega
  obtain ⟨final,fEvents,fRun,_,fBios,fIp,fSp,fAx,fDx,fRegs,fPre,fToken,fWords,fKeyboard,fFrame,fQuiet⟩ :=
    fullCompile_getToken_echo_frame_source_events false auxiliary {world with keys:=remaining} profiles haltProfile waitProfile
      compiled cPre cKeyboard cToken high (by omega) cIp upper cQuiet.queue (cQuiet.cursor.trans cIp)
      platform {cQuiet.toNativeReady with inputs:=rfl}
  have cAl : SectorLisp.X86.readByteReg called.bus.machine.arch .al=BitVec.ofNat 8 key.word.toNat := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,cAx,
      Bool.false_eq_true,↓reduceIte,Nat.div_one]
  have cBx := cRegs .bx (by decide) (by decide) (by decide)
  have context : fullImagePrintContext called.bus.machine.arch=fullImagePrintContext before.bus.machine.arch := by
    unfold fullImagePrintContext
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,cBx]
  have requests : AssemblyPrinter.characterRequests (fullImagePrintContext called.bus.machine.arch)
      (SectorLisp.X86.readByteReg called.bus.machine.arch .al)=
      AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (BitVec.ofNat 8 key.word.toNat) := by
    rw [context,cAl]
  have combined := SectorLisp.X86.bios_execution_append cBios fBios
  rw [requests,cAl] at combined
  have returnedBp : final.bus.machine.arch.regs .bp=key.word :=
    (fRegs .bp (by decide) (by decide) (by decide)).trans cBp
  have returnedPre := fullImage_getToken_cache_world_resources fPre
    {world with keys:=remaining,teletype:=world.teletype++
      AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (BitVec.ofNat 8 key.word.toNat)}
  rw [returnedBp] at returnedPre
  have restoredReserve : reserve-2+2=reserve := by omega
  rw [restoredReserve] at returnedPre
  have requestAx : (SectorLisp.X86.putCharRequestState called.bus.machine.arch).regs .ax=
      (SectorLisp.X86.putCharRequestState (SectorLisp.X86.setReg before.bus.machine.arch .ax key.word)).regs .ax := by
    change BitVec.ofNat 16 ((called.bus.machine.arch.regs .ax).toNat%256+256*14)=
      BitVec.ofNat 16 (key.word.toNat%256+256*14)
    rw [cAx]
  have memoryFrame := cFrame.echo fFrame calledSp (by have lower:=pre.room.lower;omega)
  refine ⟨final,cEvents++fEvents,RunControl.steps_trans cRun fRun,
    SectorLisp.X86.bios_execution_steps combined,combined,fIp.trans cSaved,?_,
    fAx.trans (cRegs .dx (by decide) (by decide) (by decide)),returnedBp,?_,
    fun reg notAx notDx notBp notSp => (fRegs reg notAx notDx notSp).trans (cRegs reg notAx notBp notSp),
    returnedPre,fToken,?_,?_,memoryFrame,{fQuiet with inputs:=fQuiet.inputs.trans cQuiet.inputs}⟩
  · rw [fSp,cSp];exact BitVec.sub_add_cancel _ _
  · simpa only [cAl,requestAx] using fDx
  · intro offset above bound
    exact (fWords offset (by rw [calledSp];omega) bound).trans (cWords offset above bound)
  · simpa only [requests] using fKeyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_echo_frame_source_events
