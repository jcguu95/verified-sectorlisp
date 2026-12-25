import SlispCompiler.Correctness.FullImageApplyReadSourceEchoAlReturn
import SlispCompiler.Correctness.FullImageRead21PostSpaceJumpCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through actual keyboard/CALL149/all-byte echo/RET and actual native CMP AL32/JBE76/E9.
The new BP input cache and original resource view remain distinct.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_post_space_jump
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
    ∃ first rest target, ∃ (called serviced echoed compared branched final : InputControl.State Memory) (events nativeEvents returnEvents : List RunControl.Event) (compareEvent branchEvent jumpEvent : RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      nativeEvents.length=35 ∧ returnEvents.length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 19 else 4) ∧ (nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent]).length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 57 else 42) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary serviced) returnEvents (.ordinary echoed) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary echoed) compareEvent (.ordinary compared) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary compared) branchEvent (.ordinary branched) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary branched) jumpEvent (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 57 else 51) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 57 else 51) before.bus.machine.arch final.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
        (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩] else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+59) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=false ∧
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
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,called,serviced,echoed,echoEvents,nativeEvents,returnEvents,
    found,scanFound,nextFound,symbolEq,cell,echoRun,nativeLength,returnLength,totalLength,returnRun,core,bios,request,
    echoIp,al,bp,di,token,firstBound,dl,boundary,resources,sp,saved,words,quietEcho,keyboardEcho⟩ :=
    fullCompile_apply_read_source_echo_al_return auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  let after : SectorLisp.X86.BiosWorld :=
    {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
      [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
  obtain ⟨compared,compareEvent,compareRun,cpu1,core1,bios1,_,ip1,condition,regs1,memory1,segments1,resources1,token1,
    words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_read21_post_space_cache_view_events after profiles haltProfile waitProfile compiled resources keyboardEcho nextFound
      (by simpa [Nat.add_assoc] using echoIp) token platform {quietEcho with inputs:=rfl}
  have notTaken : SectorLisp.X86.conditionHolds compared.bus.machine.arch.flags .belowOrEqual=false := by
    rw [condition,al];simp only [show ¬ (AssemblyConcrete.readerInput semantic).pending.toNat≤32 by omega,decide_false]
  obtain ⟨branched,branchEvent,branchRun,core2,bios2,_,ip2,regs2,memory2,segments2,flags2,resources2,token2,words2,
    queue2,cursor2,ready2,keyboard2⟩ :=
    fullCompile_read21_post_space_jbe_cache_view_events after profiles haltProfile waitProfile compiled resources1 keyboard1 nextFound
      ip1 token1 queue1 cursor1 platform {ready1 with inputs:=rfl}
  rw [notTaken] at ip2 queue2 cursor2
  obtain ⟨_,final,jumpEvent,jumpLabel,jumpRun,cpu3,core3,bios3,_,ip3,regs3,memory3,segments3,flags3,resources3,token3,words3,
    quiet3,keyboard3⟩ :=
    fullCompile_read21_post_space_jump_cache_view_events false after profiles haltProfile waitProfile compiled resources2 keyboard2
      nextFound ip2 token2 queue2 cursor2 platform {ready2 with inputs:=rfl}
  have finalRegs : final.bus.machine.arch.regs=echoed.bus.machine.arch.regs := regs3.trans (regs2.trans regs1)
  have finalMemory : final.bus.machine.arch.memory=echoed.bus.machine.arch.memory := memory3.trans (memory2.trans memory1)
  have finalSegments : final.bus.machine.arch.segments=echoed.bus.machine.arch.segments := segments3.trans (segments2.trans segments1)
  have tailCore : SectorLisp.X86.ArchitectureCore.Steps 3 echoed.bus.machine.arch final.bus.machine.arch :=
    .succ core1 (.succ core2 (.succ core3 (.zero _)))
  have newCore : SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 57 else 51)
      before.bus.machine.arch final.bus.machine.arch := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    · simpa only [cr,↓reduceIte] using fullImageGcArchitectureCore_steps_trans core tailCore
    · simpa only [cr,↓reduceIte] using fullImageGcArchitectureCore_steps_trans core tailCore
  have tailBios : SectorLisp.X86.BiosExecution 3 echoed.bus.machine.arch final.bus.machine.arch after after [] := by
    simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append bios1 (SectorLisp.X86.bios_execution_append bios2 bios3)
  have newBios : SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 57 else 51)
      before.bus.machine.arch final.bus.machine.arch world after
      (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩]
        else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    · simpa only [cr,↓reduceIte,List.append_nil] using SectorLisp.X86.bios_execution_append bios tailBios
    · simpa only [cr,↓reduceIte,List.append_nil] using SectorLisp.X86.bios_execution_append bios tailBios
  have newLength : (nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent]).length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 57 else 42) := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    all_goals simp only [cr,↓reduceIte] at totalLength ⊢
    all_goals simp only [List.length_append,List.length_cons,List.length_nil] at totalLength ⊢
    all_goals omega
  have finalAl : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    unfold SectorLisp.X86.readByteReg;rw [finalRegs];exact al
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat) := by
    unfold SectorLisp.X86.readByteReg;rw [finalRegs];exact dl
  have finalBoundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [finalMemory,finalSegments];exact boundary
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [finalRegs];exact (words3 _).trans ((words2 _).trans ((words1 _).trans saved))
  exact ⟨first,rest,target,called,serviced,echoed,compared,branched,final,echoEvents++[compareEvent,branchEvent,jumpEvent],
    nativeEvents,returnEvents,compareEvent,branchEvent,jumpEvent,found,scanFound,nextFound,symbolEq,cell,
    RunControl.steps_trans echoRun (.next compareRun (.next branchRun (.next jumpRun (.refl _)))),
    nativeLength,returnLength,newLength,returnRun,compareRun,branchRun,jumpRun,newCore,newBios,request,
    by simpa [Nat.add_assoc] using ip3,finalAl,by rw [flags3,flags2];exact notTaken,
    (congrFun finalRegs .bp).trans bp,(congrFun finalRegs .di).trans di,token3,firstBound,finalDl,finalBoundary,
    resources3,(congrFun finalRegs .sp).trans sp,finalSaved,
    by intro offset above bounded;exact (words3 offset).trans ((words2 offset).trans ((words1 offset).trans (words offset above bounded))),
    {quiet3 with inputs:=quiet3.inputs.trans (ready2.inputs.trans (ready1.inputs.trans quietEcho.inputs))},keyboard3⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_post_space_jump
