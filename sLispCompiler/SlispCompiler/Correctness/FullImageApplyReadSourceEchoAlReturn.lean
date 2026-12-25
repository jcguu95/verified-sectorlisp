import SlispCompiler.Correctness.FullImageApplyReadSourceEchoCrAlReturn
import SlispCompiler.Correctness.FullImageApplyReadSourceEchoNonCrAlReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 through actual keyboard/CALL149/all-byte echo and RET.
The new BP input cache and original resource view remain distinct.
aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_echo_al_return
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
    ∃ first rest target, ∃ (called serviced final : InputControl.State Memory) (events nativeEvents returnEvents : List RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      nativeEvents.length=35 ∧ returnEvents.length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 19 else 4) ∧ (nativeEvents++returnEvents).length=(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 54 else 39) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary serviced) returnEvents (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 54 else 48) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then 54 else 48) before.bus.machine.arch final.bus.machine.arch world
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])}
        (if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch),.teletype ⟨10,0,2⟩] else [.keyboard key,.teletype (SectorLisp.X86.teletypeRequest called.bus.machine.arch)]) ∧
      SectorLisp.X86.teletypeRequest called.bus.machine.arch=⟨BitVec.ofNat 8 key.word.toNat,0,2⟩ ∧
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
        {world with keys:=remaining,teletype:=world.teletype++(if (BitVec.ofNat 8 key.word.toNat : Byte)=13 then [SectorLisp.X86.teletypeRequest called.bus.machine.arch,⟨10,0,2⟩] else [SectorLisp.X86.teletypeRequest called.bus.machine.arch])} (keyboardCursor+2) := by
  by_cases cr : (BitVec.ofNat 8 key.word.toNat : Byte)=13
  · have actual := fullCompile_apply_read_source_echo_cr_al_return auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet cr
    simpa only [cr,↓reduceIte] using actual
  · obtain ⟨first,rest,target,called,serviced,final,events,nativeEvents,returnEvents,
      found,scanFound,nextFound,symbolEq,cell,run,nativeLength,returnLength,totalLength,returnRun,
      core,bios,request,_,ip,al,bp,di,token,firstBound,dl,boundary,resources,sp,saved,words,quietFinal,keyboardFinal⟩ :=
      fullCompile_apply_read_source_echo_nonCr_al_return auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet cr
    refine ⟨first,rest,target,called,serviced,final,events,nativeEvents,returnEvents,
      found,scanFound,nextFound,symbolEq,cell,run,nativeLength,?_,?_,returnRun,?_,?_,request,
      ip,al,bp,di,token,firstBound,dl,boundary,resources,sp,saved,words,quietFinal,?_⟩
    · simpa only [cr,↓reduceIte] using returnLength
    · simpa only [cr,↓reduceIte] using totalLength
    · simpa only [cr,↓reduceIte] using core
    · simpa only [cr,↓reduceIte] using bios
    · simpa only [cr,↓reduceIte] using keyboardFinal
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_echo_al_return
