/- Full original READ334 source, including arbitrary nested lists, returns
   its actual caller in one ordinary trace. Resource assumptions are explicit;
   no supplied scan or machine-success child remains.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReadSourceFirstObjectCertificate
import SlispCompiler.Correctness.FullImageApplyReadSourceClassifiedNativeBody
import SlispCompiler.Correctness.FullImageOrdinaryQuietRebase
import SectorLisp.X86.TokenScanBounds
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_apply_read_source_uniform_ordinary_return
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {keyboardCursor : Word}
    {localEnvironment arguments value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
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
    (entry : before.bus.machine.arch.ip=334) (recursiveReserve : 15904+sourceReserve≤reserve)
    (bufferRoom : 32768+4*output.eval.data.next+semantic.eval.world.keys.length+1≤65528)
    (worldIdentity : world=semantic.eval.world)
    (compatibleLimit : limit≤image.layout.symbolLimit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (finalState : AssemblyReader.ReaderState) (final : InputControl.State Memory)
      (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      output=AssemblyConcrete.readerOutput finalState ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world output.eval.world observations ∧
      FullImageReturnedExecutionPre image output final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=finalState.pending ∧
      final.bus.machine.arch.regs .bp=output.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨first,finalState,objectEvents,objectBudget,observed,objectCertificate,outputEq,eventsEq,objectAllowance,outputWithin⟩ :=
    fullImage_read_source_first_object_certificate source kind
  have localAllowance : 16≤sourceReserve := by
    have allowance := AssemblyReader.object_stack_local objectCertificate
    change 16≤objectBudget at allowance
    omega
  obtain ⟨target,middle,firstEvents,firstCount,middleCursor,firstRun,_,firstBios,middlePre,middleKeyboard,middleToken,
    middleIp,middleSp,middleDl,_,middleBuffer,middleBoundary,middleWords,middleQuiet,
    _,_,_,_,firstSuffix,middleDi,_,_,_,selected,_,middleSemantic,firstWorldEq,firstEventsEq⟩ :=
    fullCompile_apply_read_source_classified_native_body auxiliary world profiles haltProfile waitProfile compiled pre keyboard stub data
      source kind functionWord argumentWord entry (by omega) bufferRoom worldIdentity observed platform quiet
  rw [middleSemantic] at middlePre
  rw [firstWorldEq] at middleKeyboard firstBios
  rw [firstEventsEq] at firstBios
  have boundary : SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc=BitVec.ofNat 16 16416 :=
    fullCompile_initial_stack_boundary compiled data pre.dataSegment
  have buffer : SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 :=
    fullCompile_read20_source_buffer_boundary_word compiled data pre.dataSegment
  have childSafe : (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc).toNat+objectBudget≤
      (middle.bus.machine.arch.regs .sp).toNat := by
    rw [middleBoundary,boundary,middleSp]
    change 16416+objectBudget≤(before.bus.machine.arch.regs .sp).toNat
    have lower:=pre.room.lower;omega
  have finalNext : finalState.eval.data.next=output.eval.data.next := congrArg (fun st : AssemblyConcrete.RuntimeEvalState => st.eval.data.next) outputEq.symm
  have remainingLength : first.remaining.length≤semantic.eval.world.keys.length := by
    rw [firstSuffix,List.length_drop];omega
  have childScratch : 32768+4*finalState.eval.data.next+
      (AssemblyReader.scanState fullImageReaderContext (AssemblyConcrete.readerInput semantic) first).eval.world.keys.length+2<65534 := by
    change 32768+4*finalState.eval.data.next+first.remaining.length+2<65534
    rw [finalNext];omega
  have childBuffer : 32768+4*finalState.eval.data.next+
      (AssemblyReader.scanState fullImageReaderContext (AssemblyConcrete.readerInput semantic) first).eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [middleBuffer,buffer]
    change 32768+4*finalState.eval.data.next+first.remaining.length+1≤65528
    rw [finalNext];omega
  have tokenEnd : 32768+4*semantic.eval.data.next+first.token.length+1<65536 := by
    have heap:=fullImage_read_source_heap_monotone source kind
    have initial : (32768+4*semantic.eval.data.next)+([] : List Byte).length+semantic.eval.world.keys.length+1<65536 := by
      simp only [List.length_nil,Nat.add_zero];omega
    exact SectorLisp.X86.scan_token_scratch_bound initial observed
  have capacity : finalState.eval.data.next<8192 := by rw [finalNext];omega
  have within : finalState.finish≤limit := by rw [outputEq] at outputWithin;exact outputWithin
  have room : finalState.finish≤image.layout.symbolLimit := Nat.le_trans within compatibleLimit
  have contract := fullCompile_object_stack_ordinary_return_contract compiled objectCertificate
  obtain ⟨final,objectTrace,objectCount,finalCursor,objectRun,_,objectBios,finalPre,finalKeyboard,
    finalIp,finalSp,finalAx,finalDl,finalBp,finalBoundary,finalBuffer,finalWords,finalQuiet⟩ :=
    contract auxiliary profiles haltProfile waitProfile middlePre middleKeyboard (by omega) middleDl selected middleIp middleToken middleDi
      tokenEnd childSafe childScratch childBuffer capacity room within fields platform middleQuiet.rebase
  rw [←outputEq] at finalPre
  have finalWorld : finalState.eval.world=output.eval.world := congrArg (fun st : AssemblyConcrete.RuntimeEvalState => st.eval.world) outputEq.symm
  have finalCache : finalState.eval.cache=output.eval.cache := congrArg (fun st : AssemblyConcrete.RuntimeEvalState => st.eval.cache) outputEq.symm
  rw [finalWorld] at finalKeyboard
  have bios := SectorLisp.X86.bios_execution_append firstBios objectBios
  rw [←eventsEq,finalWorld] at bios
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [finalIp,middleSp];exact middleWords _ (Nat.le_refl _) pre.room.upper
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [finalSp,middleSp]
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (finalWords offset (by rw [middleSp];exact above) bound).trans (middleWords offset above bound)
  exact ⟨finalState,final,firstEvents++objectTrace,firstCount+objectCount,finalCursor,outputEq,
    RunControl.steps_trans firstRun objectRun,SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalKeyboard,
    caller,stack,finalAx,finalDl,finalBp.trans finalCache,finalBoundary.trans middleBoundary,finalBuffer.trans middleBuffer,words,
    (middleQuiet.toNativeReady.trans finalQuiet.toNativeReady).fresh finalQuiet.queue finalQuiet.cursor⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_uniform_ordinary_return
