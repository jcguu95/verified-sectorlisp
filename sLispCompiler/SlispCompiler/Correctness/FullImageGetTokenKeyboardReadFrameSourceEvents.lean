import SlispCompiler.Correctness.FullImageKeyboardCallerByteFrame
import SlispCompiler.Correctness.FullImageGetTokenKeyboardXorNaturalSourceEvents
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardReturnReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Arbitrary-token natural XOR/INT16/handler/IRET source events.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_keyboard_read_frame_source_events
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
      SectorLisp.X86.ArchitectureCore.Steps 13 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+4) ∧
      final.bus.machine.arch.regs .ax=key.word ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) ∧
      FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨cleared,xEvent,xRun,_,_,xBios,xArch,xIp,xAx,xPre,xToken,xWords,_,_,_,xQueue,xCursor,xReady,xStub,xKeyboard⟩ :=
    fullCompile_getToken_keyboard_xor_natural_source_events queued auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry tokenRep queue cursor oddQueued platform ready
  let nextQueued := decide (site%2=1)
  have nextQueue : cleared.bus.machine.prefetch.bytes=if nextQueued then [0xcd] else [] := by
    rw [xQueue];by_cases even : site%2=0
    · simp [nextQueued,even]
    · have odd : site%2=1 := by omega
      simp [nextQueued,odd]
  have nextCursor : cleared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+2+(if nextQueued then 1 else 0)) := by
    rw [xCursor];by_cases even : site%2=0
    · simp [nextQueued,even]
    · have odd : site%2=1 := by omega
      simp [nextQueued,odd]
  have alignment : nextQueued=decide ((site+2)%2=1) := by
    simp [nextQueued]
  have function : SectorLisp.X86.readByteReg cleared.bus.machine.arch .ah=0 := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh]
    rw [xAx];rfl
  obtain ⟨final,kEvents,kRun,_,_,kActual,kBios,kPre,kIp,kSegments,kRegs,kAx,_,_,_,kToken,kWords,_,kKeyboard,kQuiet⟩ :=
    fullCompile_read21_source_keyboard_return_ready nextQueued world profiles haltProfile waitProfile compiled xPre xKeyboard xStub
      found xIp available function xToken high covered nextQueue nextCursor alignment platform {xReady with inputs:=rfl}
  have registers (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) : cleared.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [xArch]
    change (SectorLisp.X86.setReg before.bus.machine.arch .ax _).regs reg=_
    simp [SectorLisp.X86.setReg,notAx]
  have combined := SectorLisp.X86.bios_execution_append xBios kBios
  simp only [List.nil_append] at combined
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+4) := by
    rw [kIp,xIp];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (site+2) 2
  have clearMemory : cleared.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [xArch];rfl
  have clearSegments : cleared.bus.machine.arch.segments=before.bus.machine.arch.segments := by
    rw [xArch];rfl
  have layout := fullImage_read21_interrupt_layout compiled xPre (show 6≤reserve by omega)
  have memoryFrame : FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch := by
    refine ⟨kSegments.trans clearSegments,?_⟩
    intro point privateOutside stackOutside
    have keyboardBytes :
        (fullImageKeyboardQueueReturned cleared.bus.machine.arch
          (SectorLisp.X86.encodeFlags cleared.bus.machine.arch.flags)).memory point=cleared.bus.machine.arch.memory point :=
      fullImage_keyboard_queue_call_global_frame (before:=cleared.bus.machine.arch) (point:=point)
        (image:=SectorLisp.X86.encodeFlags cleared.bus.machine.arch.flags)
        xKeyboard.code xKeyboard.vector layout privateOutside
        (by rw [registers .sp (by decide)];exact stackOutside)
    rw [kActual]
    exact keyboardBytes.trans (congrFun clearMemory point)
  exact ⟨final,xEvent::kEvents,.next xRun kRun,SectorLisp.X86.bios_execution_steps combined,combined,ip,kAx,
    fun reg notAx => (kRegs reg notAx).trans (registers reg notAx),kPre,kToken,
    fun offset above => (kWords offset (by rw [registers .sp (by decide)];exact above)).trans (xWords offset),
    kKeyboard,memoryFrame,{kQuiet with inputs:=kQuiet.inputs.trans xReady.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_read_frame_source_events
