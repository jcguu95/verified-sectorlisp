import SlispCompiler.Correctness.FullImageApplyReadSourceDelimiterBranch
import SlispCompiler.Correctness.FullImageRead21LookParenControlCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through the conditional delimiter/look-paren tail.
Both old pending cases retain the original resource guards and actual keyboard observations.
Segment event counts exclude the unexported original READ27 prefix count.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_look_paren_control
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
    ∃ first rest target, ∃ (called initial final : InputControl.State Memory) (events segmentEvents tailEvents : List RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧ lookupLabel image.labels 22=.ok (target+80) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (events++tailEvents) (.ordinary final) ∧
      segmentEvents.length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 45) ∧
      tailEvents.length=(if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then 0 else 3) ∧
      (segmentEvents++tailEvents).length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 45)+(if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then 0 else 3) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary initial) tailEvents (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps ((if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 54)+(if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then 0 else 3)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution ((if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 60 else 54)+(if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then 0 else 3)) before.bus.machine.arch final.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])} (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩] else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
      final.bus.machine.arch.ip=(if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then BitVec.ofNat 16 (target+80) else if 41<(SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat)).toNat then BitVec.ofNat 16 (target+14) else BitVec.ofNat 16 (target+80)) ∧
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
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,called,serviced,echoed,compared,branched,jumped,delimited,initial,events,nativeEvents,returnEvents,delimiterBranchEvents,
    compareEvent,branchEvent,jumpEvent,delimiterEvent,found,scanFound,nextFound,finishFound,symbolEq,cell,initialRun,
    nativeLength,returnLength,branchLength,totalLength,returnRun,compareRun,branchRun,jumpRun,delimiterStep,delimiterRun,
    core,bios,request,ip,al,condition,bp,di,token,firstBound,dl,boundary,resources,sp,saved,words,initialQuiet,initialKeyboard⟩ :=
    fullCompile_apply_read_source_delimiter_branch auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  let postWorld : SectorLisp.X86.BiosWorld := {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
  let extra : Nat := if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then 0 else 3
  have tail : ∃ final tailEvents,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary initial) tailEvents (.ordinary final) ∧ tailEvents.length=extra ∧
      SectorLisp.X86.ArchitectureCore.Steps extra initial.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution extra initial.bus.machine.arch final.bus.machine.arch postWorld postWorld [] ∧
      final.bus.machine.arch.ip=(if (AssemblyConcrete.readerInput semantic).pending.toNat≤41 then BitVec.ofNat 16 (target+80) else if 41<(SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat)).toNat then BitVec.ofNat 16 (target+14) else BitVec.ofNat 16 (target+80)) ∧
      final.bus.machine.arch.regs=initial.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=initial.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=initial.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-2) ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] ∧
      FullImageGcRecursiveEventQuiet initial final ∧ FullImageKeyboardEnvironment final.bus.machine.arch postWorld (keyboardCursor+2) := by
    by_cases old : (AssemblyConcrete.readerInput semantic).pending.toNat≤41
    · refine ⟨initial,[],.refl _,by simp [extra,old],?_,?_,?_,rfl,rfl,rfl,resources,token,{initialQuiet with inputs:=rfl},initialKeyboard⟩
      · simpa [extra,old] using SectorLisp.X86.ArchitectureCore.Steps.zero initial.bus.machine.arch
      · simpa [extra,old] using SectorLisp.X86.BiosExecution.zero initial.bus.machine.arch postWorld
      · simpa [old] using ip
    · have lookEntry : initial.bus.machine.arch.ip=BitVec.ofNat 16 ((target+40)+29) := by simpa [old,Nat.add_assoc] using ip
      obtain ⟨next,final,tailEvents,foundNext,_,run2,length2,core2,bios2,ip2,_,regs2,memory2,segments2,pre2,token2,_,quiet2,keyboard2⟩ :=
        fullCompile_read21_look_paren_control_cache_view_events postWorld profiles haltProfile waitProfile compiled resources initialKeyboard
          nextFound lookEntry token platform {initialQuiet with inputs:=rfl}
      have nextEq : next=target+14 := by rw [scanFound] at foundNext;exact (Except.ok.inj foundNext).symm
      rw [dl,nextEq] at ip2
      exact ⟨final,tailEvents,run2,by simpa [extra,old] using length2,by simpa [extra,old] using core2,
        by simpa [extra,old] using bios2,by simpa [old,Nat.add_assoc] using ip2,regs2,memory2,segments2,pre2,token2,quiet2,keyboard2⟩
  obtain ⟨final,tailEvents,tailRun,tailLength,tailCore,tailBios,finalIp,regs2,memory2,segments2,pre2,token2,quiet2,keyboard2⟩ := tail
  let segmentEvents := nativeEvents++returnEvents++[compareEvent,branchEvent,jumpEvent,delimiterEvent]++delimiterBranchEvents
  have finalAl : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    unfold SectorLisp.X86.readByteReg;rw [regs2];exact al
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte (BitVec.ofNat 8 key.word.toNat) := by
    unfold SectorLisp.X86.readByteReg;rw [regs2];exact dl
  have finalBoundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [memory2,segments2];exact boundary
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [regs2];unfold SectorLisp.X86.loadWord;rw [memory2,segments2];exact saved
  exact ⟨first,rest,target,called,initial,final,events,segmentEvents,tailEvents,found,scanFound,nextFound,finishFound,symbolEq,cell,
    RunControl.steps_trans initialRun tailRun,totalLength,tailLength,by rw [List.length_append,totalLength,tailLength],tailRun,
    fullImageGcArchitectureCore_steps_trans core tailCore,
    by simpa only [List.append_nil] using SectorLisp.X86.bios_execution_append bios tailBios,
    request,finalIp,finalAl,(congrFun regs2 .bp).trans bp,(congrFun regs2 .di).trans di,token2,firstBound,finalDl,finalBoundary,pre2,
    (congrFun regs2 .sp).trans sp,finalSaved,
    by intro offset above bounded;unfold SectorLisp.X86.loadWord;rw [memory2,segments2];exact words offset above bounded,
    {quiet2 with inputs:=quiet2.inputs.trans initialQuiet.inputs},keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_look_paren_control
