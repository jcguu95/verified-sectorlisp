import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardCall
import SlispCompiler.Correctness.FullImageRaw149SourceCacheService
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through actual keyboard/CALL149 and its first INT10/IRET.
The complete original source guard/budget and transient BP role are retained.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_echo_service
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (nativeReserve : 15906≤reserve)
    (nonspace : 32<(AssemblyConcrete.readerInput semantic).pending.toNat)
    (capacity : 32768+4*semantic.eval.data.next≤65528)
    (available : world.keys=key::remaining)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target called requested serviced prefixEvents nativeEvents requestEvent videoEvents,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (prefixEvents++nativeEvents) (.ordinary called) ∧
      nativeEvents.length=23 ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary called) requestEvent (.ordinary requested) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary requested) videoEvents (.ordinary serviced) ∧
      videoEvents.length=11 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        (prefixEvents++nativeEvents++requestEvent::videoEvents) (.ordinary serviced) ∧
      (nativeEvents++requestEvent::videoEvents).length=35 ∧
      SectorLisp.X86.ArchitectureCore.Steps 44 before.bus.machine.arch serviced.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 44 before.bus.machine.arch serviced.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]}
        [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)] ∧
      called.bus.machine.arch.ip=149 ∧ serviced.bus.machine.arch.ip=153 ∧
      serviced.bus.machine.arch=fullImageTeletypeReturned (SectorLisp.X86.putCharRequestState called.bus.machine.arch) ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
      serviced.bus.machine.arch.regs .bp=key.word ∧
      serviced.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next+1 ∧
      SectorLisp.X86.TokenPrefixRep serviced.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg serviced.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.loadWord serviced.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg serviced.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-4) ∧
      serviced.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord serviced.bus.machine.arch .ss (serviced.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (target+49) ∧
      SectorLisp.X86.loadWord serviced.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord serviced.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before serviced ∧
      FullImageKeyboardEnvironment serviced.bus.machine.arch
        {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,middle,returned,cached,called,prefixEvents,serviceEvents,moveEvent,callEvent,
    found,scanFound,nextFound,symbolEq,cell,prefixRun,serviceRun,serviceLength,moveRun,callRun,nativeRun,nativeLength,
    wholeRun,core41,bios41,_,_,calledIp,calledAX,calledBP,calledDI,calledToken,firstBound,calledDL,calledBoundary,
    calledPre,calledStack,pushed,saved,calledWords,calledQuiet,calledKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_call auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  obtain ⟨requested,serviced,requestEvent,videoEvents,requestRun,videoRun,videoLength,echoRun,echoLength,core3,bios3,
    actual,servicedIp,_,regs,segments,_,resources,_,token2,boundary2,words2,quiet2,keyboard2⟩ :=
    fullCompile_raw149_source_cache_service {world with keys:=remaining} profiles haltProfile waitProfile compiled calledPre calledKeyboard
      calledToken (by omega) (by omega) calledIp platform {calledQuiet with inputs:=rfl}
  have upper : (called.bus.machine.arch.regs .sp).toNat+1<32768 := calledPre.room.upper
  have sp : serviced.bus.machine.arch.regs .sp=called.bus.machine.arch.regs .sp := regs .sp (by decide)
  have request : SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ := by
    have bx : called.bus.machine.arch.regs .bx=2 := calledPre.bx
    simp only [SectorLisp.X86.teletypeRequest,SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,bx,calledAX]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.div_one]
    rfl
  have pushed2 : SectorLisp.X86.loadWord serviced.bus.machine.arch .ss (serviced.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (target+49) := by
    rw [sp];exact (words2 _ (Nat.le_refl _) upper).trans pushed
  have dec2 : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by have h:=pre.room.lower;omega)
  have dec4 : (before.bus.machine.arch.regs .sp-4).toNat=(before.bus.machine.arch.regs .sp).toNat-4 :=
    SectorLisp.X86.word_decrement_toNat _ 4 (by have h:=pre.room.lower;omega)
  have saved2 : SectorLisp.X86.loadWord serviced.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2)=185 :=
    (words2 _ (by rw [calledStack,dec4,dec2];omega) (by rw [dec2];have h:=pre.room.upper;omega)).trans saved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord serviced.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words2 offset (by rw [calledStack,dec4];omega) bounded).trans (calledWords offset above bounded)
  have pending : SectorLisp.X86.readByteReg serviced.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] at calledDL ⊢
    rw [regs .dx (by decide)];exact calledDL
  have bios : SectorLisp.X86.BiosExecution 44 before.bus.machine.arch serviced.bus.machine.arch world
      {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]}
      [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)] := by
    simpa using SectorLisp.X86.bios_execution_append bios41 bios3
  exact ⟨first,rest,target,called,requested,serviced,prefixEvents,serviceEvents++[moveEvent,callEvent],requestEvent,videoEvents,
    found,scanFound,nextFound,symbolEq,cell,by simpa [List.append_assoc] using wholeRun,nativeLength,requestRun,videoRun,videoLength,
    by simpa [List.append_assoc] using RunControl.steps_trans wholeRun echoRun,
    by rw [List.length_append,nativeLength];simp only [List.length_cons,videoLength],
    fullImageGcArchitectureCore_steps_trans core41 core3,bios,calledIp,servicedIp,actual,request,
    (regs .bp (by decide)).trans calledBP,(regs .di (by decide)).trans calledDI,token2,firstBound,pending,
    boundary2.trans calledBoundary,resources,sp.trans calledStack,pushed2,saved2,callerWords,
    {quiet2 with inputs:=quiet2.inputs.trans calledQuiet.inputs},keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_echo_service
