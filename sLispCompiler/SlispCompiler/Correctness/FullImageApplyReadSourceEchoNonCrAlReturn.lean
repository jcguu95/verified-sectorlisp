import SlispCompiler.Correctness.FullImageApplyReadSourceEchoService
import SlispCompiler.Correctness.FullImagePutCharReturnCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through actual keyboard/CALL149/nonCR echo and RET.
The new BP input cache and original resource view remain distinct.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_echo_nonCr_al_return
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (notCr : (BitVec.ofNat 8 key.word.toNat : Byte)≠13) :
    ∃ first rest target, ∃ (called serviced final : InputControl.State Memory) (events nativeEvents returnEvents : List RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      nativeEvents.length=35 ∧ returnEvents.length=4 ∧ (nativeEvents++returnEvents).length=39 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary serviced) returnEvents (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 48 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 48 before.bus.machine.arch final.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]}
        [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)] ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
      final.bus.machine.arch=SectorLisp.X86.putCharReturn serviced.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+49) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending ∧
      final.bus.machine.arch.regs .bp=key.word ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next+1 ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-2) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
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
  have bios44 : SectorLisp.X86.BiosExecution 44 before.bus.machine.arch serviced.bus.machine.arch world
      {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]}
      [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)] := by
    simpa using SectorLisp.X86.bios_execution_append bios41 bios3
  have keyAl : SectorLisp.X86.readByteReg called.bus.machine.arch .al=BitVec.ofNat 8 key.word.toNat :=
    congrArg (fun request : SectorLisp.X86.TeletypeRequest => request.character) request
  have serviceAl : SectorLisp.X86.readByteReg serviced.bus.machine.arch .al=BitVec.ofNat 8 key.word.toNat := by
    rw [actual]
    change SectorLisp.X86.readByteReg (SectorLisp.X86.putCharRequestState called.bus.machine.arch) .al=BitVec.ofNat 8 key.word.toNat
    exact (SectorLisp.X86.readByteReg_write_paired called.bus.machine.arch .ah 14).trans keyAl
  have servicedUpper : (serviced.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [sp,calledStack,dec4];have h:=pre.room.upper;have h:=pre.room.lower;omega
  obtain ⟨final,returnEvents,returnRun,returnLength,cpu4,core4,bios4,actual4,ip4,sp4,ax4,dx4,regs4,memory4,segments4,
    resources4,words4,quiet4⟩ :=
    fullCompile_put_char_return_cache_view_events
      {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]}
      profiles haltProfile waitProfile compiled resources servicedIp (by rw [serviceAl];exact notCr) servicedUpper platform {quiet2 with inputs:=rfl}
  have originalStack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by
    rw [sp4,sp,calledStack]
    have arithmetic : before.bus.machine.arch.regs .sp-4=before.bus.machine.arch.regs .sp-2-2 := by
      rw [BitVec.sub_sub];rfl
    rw [arithmetic,BitVec.sub_add_cancel]
  have originalResources : FullImageExecutionPre image semantic
      (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-2) := by
    have charge : reserve-4+2=reserve-2 := by omega
    rw [charge] at resources4;exact resources4
  have tokenFinal : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] := by
    refine ⟨token2.bound,token2.nonzero,?_⟩
    intro i inside;rw [memory4,segments4];exact token2.bytes i inside
  have pendingAl : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    change BitVec.ofNat 8 ((final.bus.machine.arch.regs .ax).toNat/1)=_
    rw [ax4]
    exact pending
  have normalized : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat) := by
    change BitVec.ofNat 8 ((final.bus.machine.arch.regs .dx).toNat/1)=_
    rw [dx4]
    change SectorLisp.X86.readByteReg serviced.bus.machine.arch .al=_
    rw [serviceAl]
    unfold SectorLisp.X86.normalizeEchoByte
    exact (ite_eq_right notCr).symm
  have boundaryFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [memory4,segments4];exact boundary2.trans calledBoundary
  have savedFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [originalStack];exact (words4 _).trans saved2
  have finalCallers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words4 offset).trans (callerWords offset above bounded)
  have wholeEcho := RunControl.steps_trans wholeRun echoRun
  have native35 : (serviceEvents++[moveEvent,callEvent]++requestEvent::videoEvents).length=35 := by
    rw [List.length_append,nativeLength];simp only [List.length_cons,videoLength]
  have bios48 : SectorLisp.X86.BiosExecution 48 before.bus.machine.arch final.bus.machine.arch world
      {world with keys:=remaining,teletype:=world.teletype++[SectorLisp.X86.teletypeRequest called.bus.machine.arch]}
      [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)] := by
    simpa using SectorLisp.X86.bios_execution_append bios44 bios4
  exact ⟨first,rest,target,called,serviced,final,_,serviceEvents++[moveEvent,callEvent]++requestEvent::videoEvents,returnEvents,
    found,scanFound,nextFound,symbolEq,cell,RunControl.steps_trans wholeEcho returnRun,native35,returnLength,
    by simp only [List.length_append,native35,returnLength],returnRun,
    fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans core41 core3) core4,bios48,request,
    actual4,ip4.trans pushed2,pendingAl,(regs4 .bp (by decide) (by decide) (by decide)).trans ((regs .bp (by decide)).trans calledBP),
    (regs4 .di (by decide) (by decide) (by decide)).trans ((regs .di (by decide)).trans calledDI),tokenFinal,firstBound,normalized,
    boundaryFinal,originalResources,originalStack,savedFinal,finalCallers,
    {quiet4 with inputs:=quiet4.inputs.trans (quiet2.inputs.trans calledQuiet.inputs)},keyboard2.memory_frame memory4⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_echo_nonCr_al_return
