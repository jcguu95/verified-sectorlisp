import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageGetTokenKeyboardReadFrameSourceEvents
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardCache
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual input cache BP=key.word and explicit original-BP resource view.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_cached_frame_source_events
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
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+6) ∧
      final.bus.machine.arch.regs .ax=key.word ∧ final.bus.machine.arch.regs .bp=key.word ∧
      (∀ reg,reg≠.ax → reg≠.bp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (site+4)%2=0 then [] else [0xe8]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+6+(if (site+4)%2=0 then 0 else 1)) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) ∧
      FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageNativeEventReady before final := by
  obtain ⟨returned,kEvents,kRun,_,kBios,kIp,kAx,kRegs,kPre,kToken,kWords,kKeyboard,kFrame,kQuiet⟩ :=
    fullCompile_getToken_keyboard_read_frame_source_events queued auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry tokenRep available high covered queue cursor oddQueued platform ready
  obtain ⟨final,cEvent,cRun,_,_,cBios,_,cIp,cBp,cRegs,cMemory,cSegments,_,cPre,cToken,cWords,cQueue,cCursor,cReady,cKeyboard⟩ :=
    fullCompile_read21_source_keyboard_cache {world with keys:=remaining} profiles haltProfile waitProfile compiled kPre kKeyboard
      found kIp kToken platform {kQuiet with inputs:=rfl}
  have oldBp : returned.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp := kRegs .bp (by decide)
  rw [oldBp] at cPre
  have combined := SectorLisp.X86.bios_execution_append kBios cBios
  simp only [List.append_nil] at combined
  have memoryFrame := kFrame.source_readonly cMemory cSegments
  exact ⟨final,kEvents++[cEvent],RunControl.steps_trans kRun (.next cRun (.refl _)),
    SectorLisp.X86.bios_execution_steps combined,combined,cIp,(cRegs .ax (by decide)).trans kAx,cBp.trans kAx,
    fun reg notAx notBp => (cRegs reg notBp).trans (kRegs reg notAx),cPre,cToken,
    fun offset above => (cWords offset).trans (kWords offset above),cQueue,cCursor,cKeyboard,memoryFrame,kQuiet.toNativeReady.trans cReady⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_cached_frame_source_events
