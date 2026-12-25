/- Actual terminal finite scanner return exposes source token classification.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenFinishSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenClassifiedPrefix
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem FullImageTokenKeyboardDomain.classified_finish_source_events
    (queued auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve allowance : Nat}
    {world : SectorLisp.X86.BiosWorld} {cursor : Word} {token : List Byte}
    {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before.bus.machine.arch
      limit reserve target scratch world cursor token (allowance+1))
    (available : world.keys=key::remaining)
    (stop : SectorLisp.X86.tokenDecisionTarget (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
      (SectorLisp.X86.normalizeEchoByte key.ascii)≠88)
    (shape : FullImageTokenClassifiedPrefix (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) token)
    (savedCharacter : 32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat →
      (BitVec.ofNat 8 (before.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (prefetchCursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    let requests := AssemblyReader.keyRequests fullImageReaderContext key
    let afterWorld := {world with keys:=remaining,teletype:=world.teletype++requests}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=key.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (AssemblyReader.keyEvents fullImageReaderContext key) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=key.word ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte key.ascii ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit (reserve+2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld (cursor+2) ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ token=[40]) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ token=[41]) := by
  dsimp only
  obtain ⟨final,events,count,run,core,bios,ip,sp,di,ax,si,bp,dl,resources,tokenPost,buffer,boundary,words,quiet,keyboard⟩ :=
    domain.finish_source_events queued auxiliary profiles haltProfile waitProfile compiled available stop queue prefetchCursor oddQueued platform ready
  have nonspace : 32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat := by
    by_cases space : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32
    · exact False.elim (stop ((tokenDecision_loop_iff _ _).mpr (Or.inl space)))
    · omega
  have character : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    change BitVec.ofNat 8 ((final.bus.machine.arch.regs .ax).toNat/1)=_
    rw [Nat.div_one,ax];exact savedCharacter nonspace
  exact ⟨final,events,count,run,core,bios,ip,sp,di,ax,si,bp,dl,resources,tokenPost,buffer,boundary,words,quiet,keyboard,
    di.trans domain.destination,shape.terminal_character stop character (needle:=40) (by decide) (by decide),
    shape.terminal_character stop character (needle:=41) (by decide) (by decide)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.classified_finish_source_events
