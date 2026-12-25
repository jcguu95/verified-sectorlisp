import SlispCompiler.Correctness.FullImageApplyReadSourcePostSpaceJump
import SlispCompiler.Correctness.FullImageRead21DelimiterCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through actual keyboard/CALL149/all-byte echo/RET and actual native CMP AL32/JBE76/E9 and CMP AL41.
The new BP input cache and original resource view remain distinct.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_delimiter_compare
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
    ∃ first rest target, ∃ (called serviced echoed compared branched jumped final : InputControl.State Memory) (events nativeEvents returnEvents : List RunControl.Event) (compareEvent branchEvent jumpEvent delimiterEvent : RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      nativeEvents.length=35 ∧ returnEvents.length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 19 else 4) ∧ (nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent,delimiterEvent]).length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 58 else 43) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary serviced) returnEvents (.ordinary echoed) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary echoed) compareEvent (.ordinary compared) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary compared) branchEvent (.ordinary branched) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary branched) jumpEvent (.ordinary jumped) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary jumped) delimiterEvent (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 58 else 52) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 58 else 52) before.bus.machine.arch final.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
        (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩] else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+61) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=decide ((AssemblyConcrete.readerInput semantic).pending.toNat≤41) ∧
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
      final.bus.machine.prefetch.bytes=(if (target+59)%2=0 then [] else [0x76]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+61+(if (target+59)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,called,serviced,echoed,compared,branched,jumped,jumpEvents,nativeEvents,returnEvents,
    compareEvent,branchEvent,jumpEvent,found,scanFound,nextFound,symbolEq,cell,jumpRun,nativeLength,returnLength,totalLength,
    returnRun,compareRun,branchRun,jumpStep,core,bios,request,ip,al,_,bp,di,token,firstBound,dl,boundary,resources,sp,saved,
    words,quietJump,keyboardJump⟩ :=
    fullCompile_apply_read_source_post_space_jump auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  obtain ⟨final,delimiterEvent,delimiterRun,cpu1,core1,bios1,_,ip1,condition,regs1,memory1,segments1,resources1,token1,
    words1,queue1,cursor1,ready1,keyboard1⟩ :=
    fullCompile_read21_delimiter_cache_view_events
      {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
      profiles haltProfile waitProfile compiled resources keyboardJump nextFound (by simpa [Nat.add_assoc] using ip)
      token platform {quietJump with inputs:=rfl}
  have newCore : SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 58 else 52)
      before.bus.machine.arch final.bus.machine.arch := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    · simpa only [cr,↓reduceIte] using fullImageGcArchitectureCore_steps_trans core (.succ core1 (.zero _))
    · simpa only [cr,↓reduceIte] using fullImageGcArchitectureCore_steps_trans core (.succ core1 (.zero _))
  have newBios : SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 58 else 52)
      before.bus.machine.arch final.bus.machine.arch world
      {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
      (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩]
        else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    · simpa only [cr,↓reduceIte,List.append_nil] using SectorLisp.X86.bios_execution_append bios bios1
    · simpa only [cr,↓reduceIte,List.append_nil] using SectorLisp.X86.bios_execution_append bios bios1
  have newLength : (nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent,delimiterEvent]).length=
      (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 58 else 43) := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    all_goals simp only [cr,↓reduceIte] at totalLength ⊢
    all_goals simp only [List.length_append,List.length_cons,List.length_nil] at totalLength ⊢
    all_goals omega
  have finalAl : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    unfold SectorLisp.X86.readByteReg;rw [regs1];exact al
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat) := by
    unfold SectorLisp.X86.readByteReg;rw [regs1];exact dl
  have finalBoundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [memory1,segments1];exact boundary
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [regs1];exact (words1 _).trans saved
  exact ⟨first,rest,target,called,serviced,echoed,compared,branched,jumped,final,jumpEvents++[delimiterEvent],nativeEvents,returnEvents,
    compareEvent,branchEvent,jumpEvent,delimiterEvent,found,scanFound,nextFound,symbolEq,cell,
    RunControl.steps_trans jumpRun (.next delimiterRun (.refl _)),nativeLength,returnLength,newLength,
    returnRun,compareRun,branchRun,jumpStep,delimiterRun,newCore,newBios,request,
    by simpa [Nat.add_assoc] using ip1,finalAl,by rw [condition,al],
    (congrFun regs1 .bp).trans bp,(congrFun regs1 .di).trans di,token1,firstBound,finalDl,finalBoundary,resources1,
    (congrFun regs1 .sp).trans sp,finalSaved,by intro offset above bounded;exact (words1 offset).trans (words offset above bounded),
    by simpa [Nat.add_assoc] using queue1,by simpa [Nat.add_assoc] using cursor1,
    {ready1 with inputs:=ready1.inputs.trans quietJump.inputs},keyboard1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_delimiter_compare
