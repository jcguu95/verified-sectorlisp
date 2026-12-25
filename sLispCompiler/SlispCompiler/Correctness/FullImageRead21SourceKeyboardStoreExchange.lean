import SlispCompiler.Correctness.FullImageRead20SourceKeyboardStosEntry
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual AA/96 two-step source token/keyboard/control endpoint. Natural prefetch
is preserved through both retirements. Aided by Muse Spark and Codex. -/
theorem fullCompile_read21_source_keyboard_store_exchange
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+24))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536) (nonzero : SectorLisp.X86.readByteReg before.bus.machine.arch .al≠0)
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.bus.machine.arch.regs .di).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      lookupLabel image.labels 21=.ok (target+26) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageRead20XchgArch (SectorLisp.X86.getTokenStore before.bus.machine.arch) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+1 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax ∧
      (∀ reg,reg≠.di → reg≠.ax → reg≠.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch (token++[SectorLisp.X86.readByteReg before.bus.machine.arch .al]) ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch=(fullImageRead20XchgConsumed (decide (target%2=0)) (fullImageRead20StosReturned profiles before).bus.machine).prefetch ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,event,storeRun,storeCpu,storeCore,storeBios,middleArch,middleIp,middlePre,middleToken,storeWords,_,_,_,
    middleIdentity,middleQueue,middleCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_read20_source_keyboard_stos_entry world profiles haltProfile waitProfile compiled pre keyboard stub found entry
      tokenRep destination room nonzero heapScratch platform quiet
  let queued := decide (target%2=0)
  have queue : middle.bus.machine.prefetch.bytes=if queued then [0x96] else [] := by
    rw [middleQueue];by_cases even : target%2=0 <;> simp [queued,even]
  have cursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25+(if queued then 1 else 0)) := by
    rw [middleCursor];by_cases even : target%2=0 <;> simp [queued,even]
  obtain ⟨final,tailEvent,nextFound,tailRun,tailCpu,tailCore,tailBios,tailArch,finalIp,finalPre,finalToken,tailWords,
    _,_,_,prefetch,naturalQueue,naturalCursor,tailReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read21_source_keyboard_entry queued world profiles haltProfile waitProfile compiled middlePre middleKeyboard middleStub
      found middleIp middleToken queue cursor rfl platform {middleReady with inputs:=rfl}
  have actualArch : final.bus.machine.arch=fullImageRead20XchgArch (SectorLisp.X86.getTokenStore before.bus.machine.arch) := by
    rw [tailArch,middleArch]
  have di : final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+1 := by
    rw [actualArch]
    change before.bus.machine.arch.regs .di+SectorLisp.X86.stringDelta before.bus.machine.arch 1=_
    simp [SectorLisp.X86.stringDelta,pre.direction]
  have ax : final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .si := by rw [actualArch];rfl
  have si : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .ax := by rw [actualArch];rfl
  have regs (reg : SectorLisp.X86.Reg) (notDi : reg≠.di) (notAx : reg≠.ax) (notSi : reg≠.si) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [actualArch]
    simp [fullImageRead20XchgArch,SectorLisp.X86.execute,SectorLisp.X86.getTokenStore,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.stosbData,SectorLisp.X86.setReg,SectorLisp.X86.setMemory,SectorLisp.X86.setIp,notDi,notAx,notSi]
  exact ⟨final,_,nextFound,RunControl.steps_trans (.next storeRun (.refl _)) (.next tailRun (.refl _)),
    .succ storeCpu (.succ tailCpu (.zero _)),.succ storeCore (.succ tailCore (.zero _)),
    SectorLisp.X86.bios_execution_append storeBios tailBios,actualArch,finalIp,di,ax,si,regs,finalPre,finalToken,
    fun offset bound => (tailWords offset).trans (storeWords offset bound),
    by simpa only [middleIdentity] using prefetch,naturalQueue,naturalCursor,middleReady.trans tailReady,finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_store_exchange
