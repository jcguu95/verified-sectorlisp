import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenKeyboardCachedFrameSourceEvents
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardCall
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Any represented token passes through actual keyboard/cache/E8 to echo149.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_echo_entry_frame_source_events
    (queued auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site scratch limit reserve childReserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 21=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (available : world.keys=key::remaining) (high : 32768≤scratch) (covered : 12≤reserve)
    (callCovered : 2+childReserve≤reserve)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 15 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 15 before.bus.machine.arch final.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      final.bus.machine.arch.ip=149 ∧
      final.bus.machine.arch.regs .ax=key.word ∧ final.bus.machine.arch.regs .bp=key.word ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (site+9) ∧
      (∀ reg,reg≠.ax → reg≠.bp → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit childReserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) ∧
      FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨cached,cEvents,cRun,_,cBios,cIp,cAx,cBp,cRegs,cPre,cToken,cWords,cQueue,cCursor,cKeyboard,cFrame,cReady⟩ :=
    fullCompile_getToken_keyboard_cached_frame_source_events queued auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry tokenRep available high covered queue cursor oddQueued platform ready
  obtain ⟨final,callEvent,callRun,_,_,callBios,callActual,callIp,callSp,callSaved,_,_,_,_,callPre,callToken,callKeyboard,
    callRegs,callSegments,_,callWords,callQuiet⟩ :=
    fullCompile_read21_source_keyboard_call {world with keys:=remaining} profiles haltProfile waitProfile compiled cPre callCovered cKeyboard
      cToken high found cIp cQueue cCursor platform {cReady with inputs:=rfl}
  have sp : cached.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := cRegs .sp (by decide) (by decide)
  have combined := SectorLisp.X86.bios_execution_append cBios callBios
  simp only [List.append_nil] at combined
  have ss : cached.bus.machine.arch.segments .ss=0x7c0 :=
    (cPre.stackSegment.trans cPre.dataSegment.symm).trans cPre.representation.runtime.evaluation.heap.ds
  have memoryFrame := cFrame.source_call callActual ss
    (by rw [sp];have lower:=pre.room.lower;omega) sp
  exact ⟨final,cEvents++[callEvent],RunControl.steps_trans cRun (.next callRun (.refl _)),
    SectorLisp.X86.bios_execution_steps combined,combined,callIp,(callRegs .ax (by decide)).trans cAx,
    (callRegs .bp (by decide)).trans cBp,by rw [callSp,sp],callSaved,
    fun reg notAx notBp notSp => (callRegs reg notSp).trans (cRegs reg notAx notBp),callPre,callToken,
    fun offset above bound => (callWords offset (by rw [sp];exact above) bound).trans (cWords offset above),
    callKeyboard,memoryFrame,{callQuiet with inputs:=callQuiet.inputs.trans cReady.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_echo_entry_frame_source_events
