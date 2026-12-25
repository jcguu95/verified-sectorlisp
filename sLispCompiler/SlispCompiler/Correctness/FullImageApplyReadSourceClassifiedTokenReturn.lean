/- Original READ334 finite token return to raw185, including
   keyboard/echo observations and full returned resources. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenClassifiedSourceFiniteReturnEvents
import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardEventEntry
import SlispCompiler.Correctness.FullImageReadSourceResourceBounds
import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardBufferEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_apply_read_source_classified_token_return
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {keyboardCursor : Word}
    {localEnvironment arguments value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {result : SectorLisp.X86.TokenScanResult}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334) (nativeReserve : 15906≤reserve)
    (bufferRoom : 32768+4*output.eval.data.next+semantic.eval.world.keys.length+1≤65528)
    (worldIdentity : world=semantic.eval.world)
    (observed : SectorLisp.X86.scanToken (AssemblyConcrete.readerInput semantic).pending [] semantic.eval.world.keys=some result)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    let afterWorld := {world with keys:=result.remaining,teletype:=world.teletype++fullImageSourceScanRequests semantic.eval.world.keys result.consumed}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=result.cache.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (fullImageSourceScanEvents semantic.eval.world.keys result.consumed) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*semantic.eval.data.next) result.token ∧
      final.bus.machine.arch.ip=185 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧ final.bus.machine.arch.regs .bp=result.cache.word ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      0<result.token.length ∧ semantic.eval.world.keys[result.consumed-1]?=some result.cache ∧
      1≤result.consumed ∧ result.consumed≤semantic.eval.world.keys.length ∧ result.remaining=semantic.eval.world.keys.drop result.consumed ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*semantic.eval.data.next+result.token.length) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ result.token=[40]) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ result.token=[41]) ∧
      final.bus.machine.arch.regs .cx=SectorLisp.X86.encodeCell semantic.eval.data.next := by
  dsimp only
  obtain ⟨first,rest,middle,firstEvents,symbolEq,cell,firstRun,_,_,firstBios,middleIp,_,_,middleDl,middlePre,middleData,
    middleSp,_,middleWords,middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_event_entry auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry platform quiet
  have boundary := fullCompile_initial_stack_boundary compiled middleData middlePre.dataSegment
  have bufferWord := fullCompile_read20_source_buffer_boundary_word compiled middleData middlePre.dataSegment
  have safe : (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc).toNat+2≤(middle.bus.machine.arch.regs .sp).toNat := by
    change SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc=BitVec.ofNat 16 16416 at boundary
    rw [boundary];have h := middlePre.room.lower;change 16416+2≤_;omega
  have monotone := fullImage_read_source_heap_monotone source kind
  have scratchRoom : 32768+4*semantic.eval.data.next+semantic.eval.world.keys.length+2<65534 := by omega
  have bufferSafe : 32768+4*semantic.eval.data.next+semantic.eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [bufferWord];change _≤65528;omega
  have input : world.keys=semantic.eval.world.keys := congrArg SectorLisp.X86.BiosWorld.keys worldIdentity
  have middleObserved : SectorLisp.X86.scanToken (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl) [] semantic.eval.world.keys=some result := by
    rw [middleDl];exact observed
  obtain ⟨final,secondEvents,secondCount,finalCursor,secondRun,_,secondBios,resources,keyboardOut,tokenOut,ip,sp,dl,bp,
    buffer,boundaryOut,words,finalQuiet,nonempty,lastKey,consumed,bounded,suffix,diExact,opening,closing,frontier⟩ :=
    fullCompile_getToken_classified_source_finite_return_events auxiliary world profiles haltProfile waitProfile compiled middlePre middleKeyboard
      (by omega) middleIp safe scratchRoom bufferSafe input middleObserved platform {middleQuiet with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append firstBios secondBios
  simp only [List.nil_append] at bios
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (words offset (by rw [middleSp];exact above) bound).trans (middleWords offset)
  have beforeBuffer := fullCompile_read20_source_buffer_boundary_word compiled data pre.dataSegment
  have beforeBoundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  have bufferEq : SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe :=
    bufferWord.trans beforeBuffer.symm
  have boundaryEq : SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc :=
    boundary.trans beforeBoundary.symm
  exact ⟨final,firstEvents++secondEvents,11+secondCount,finalCursor,RunControl.steps_trans firstRun secondRun,
    SectorLisp.X86.bios_execution_steps bios,bios,resources,keyboardOut,tokenOut,ip,sp.trans middleSp,dl,bp,
    buffer.trans bufferEq,boundaryOut.trans boundaryEq,callerWords,
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleQuiet.inputs},nonempty,lastKey,consumed,bounded,suffix,diExact,opening,closing,frontier⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_classified_token_return
