import SlispCompiler.Correctness.FullImageApplyReadSourceDelimiterCompare
import SlispCompiler.Correctness.FullImageRead21DelimiterBranchCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through actual keyboard/CALL149/all-byte echo/RET and actual native CMP AL32/JBE76/E9 and CMP AL41/JBE/E9.
The new BP input cache and original resource view remain distinct.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_delimiter_branch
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
    ∃ first rest target, ∃ (called serviced echoed compared branched jumped delimited final : InputControl.State Memory) (events nativeEvents returnEvents delimiterBranchEvents : List RunControl.Event) (compareEvent branchEvent jumpEvent delimiterEvent : RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧ lookupLabel image.labels 22=.ok (target+80) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      nativeEvents.length=35 ∧ returnEvents.length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 19 else 4) ∧ delimiterBranchEvents.length=2 ∧ (nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent,delimiterEvent]++delimiterBranchEvents).length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 45) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary serviced) returnEvents (.ordinary echoed) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary echoed) compareEvent (.ordinary compared) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary compared) branchEvent (.ordinary branched) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary branched) jumpEvent (.ordinary jumped) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary jumped) delimiterEvent (.ordinary delimited) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary delimited) delimiterBranchEvents (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 54) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 54) before.bus.machine.arch final.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
        (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩] else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
      final.bus.machine.arch.ip=(if decide ((AssemblyConcrete.readerInput semantic).pending.toNat≤41) then BitVec.ofNat 16 (target+80) else BitVec.ofNat 16 (target+69)) ∧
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
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,called,serviced,echoed,compared,branched,jumped,delimited,delimiterEvents,nativeEvents,returnEvents,
    compareEvent,branchEvent,jumpEvent,delimiterEvent,found,scanFound,nextFound,symbolEq,cell,delimiterRun,nativeLength,returnLength,totalLength,
    returnRun,compareRun,branchRun,jumpRun,delimiterStep,core,bios,request,ip,al,condition,bp,di,token,firstBound,dl,boundary,
    resources,sp,saved,words,queue,cursor,readyDelimiter,keyboardDelimiter⟩ :=
    fullCompile_apply_read_source_delimiter_compare auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  obtain ⟨final,delimiterBranchEvents,finishFound,branchRun2,branchLength,core2,bios2,ip2,regs2,memory2,segments2,flags2,
    resources2,token2,words2,quiet2,keyboard2⟩ :=
    fullCompile_read21_delimiter_branch_cache_view_events
      {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
      profiles haltProfile waitProfile compiled resources keyboardDelimiter nextFound (by simpa [Nat.add_assoc] using ip) token
      (by simpa [Nat.add_assoc] using queue) (by simpa [Nat.add_assoc] using cursor) platform {readyDelimiter with inputs:=rfl}
  rw [condition] at ip2
  have newCore : SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 54)
      before.bus.machine.arch final.bus.machine.arch := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    · simpa only [cr,↓reduceIte] using fullImageGcArchitectureCore_steps_trans core core2
    · simpa only [cr,↓reduceIte] using fullImageGcArchitectureCore_steps_trans core core2
  have newBios : SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 54)
      before.bus.machine.arch final.bus.machine.arch world
      {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
      (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then
        [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩]
        else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    · simpa only [cr,↓reduceIte,List.append_nil] using SectorLisp.X86.bios_execution_append bios bios2
    · simpa only [cr,↓reduceIte,List.append_nil] using SectorLisp.X86.bios_execution_append bios bios2
  have newLength : (nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent,delimiterEvent]++delimiterBranchEvents).length=
      (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 45) := by
    by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
    all_goals simp only [cr,↓reduceIte] at totalLength ⊢
    all_goals rw [List.length_append,totalLength,branchLength]
  have finalAl : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    unfold SectorLisp.X86.readByteReg;rw [regs2];exact al
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat) := by
    unfold SectorLisp.X86.readByteReg;rw [regs2];exact dl
  have finalBoundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [memory2,segments2];exact boundary
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [regs2];exact (words2 _).trans saved
  exact ⟨first,rest,target,called,serviced,echoed,compared,branched,jumped,delimited,final,delimiterEvents++delimiterBranchEvents,
    nativeEvents,returnEvents,delimiterBranchEvents,compareEvent,branchEvent,jumpEvent,delimiterEvent,
    found,scanFound,nextFound,by simpa [Nat.add_assoc] using finishFound,symbolEq,cell,
    RunControl.steps_trans delimiterRun branchRun2,nativeLength,returnLength,branchLength,newLength,
    returnRun,compareRun,branchRun,jumpRun,delimiterStep,branchRun2,newCore,newBios,request,
    by simpa [Nat.add_assoc] using ip2,finalAl,by rw [flags2];exact condition,
    (congrFun regs2 .bp).trans bp,(congrFun regs2 .di).trans di,token2,firstBound,finalDl,finalBoundary,resources2,
    (congrFun regs2 .sp).trans sp,finalSaved,by intro offset above bounded;exact (words2 offset).trans (words offset above bounded),
    {quiet2 with inputs:=quiet2.inputs.trans readyDelimiter.inputs},keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_delimiter_branch
