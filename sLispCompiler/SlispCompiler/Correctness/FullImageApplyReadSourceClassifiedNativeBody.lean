/- Actual arbitrary-token READ334 scan, raw185 dispatch and native guard,
   with the exact original reader semantic state/ledger. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplyReadSourceClassifiedTokenReturn
import SlispCompiler.Correctness.FullImageReadDispatchNativeGuardEvents
import SlispCompiler.Correctness.FullImageReadTokenInternIndices
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

private theorem native_body_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have registers : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r
    by_cases same : r=reg
    · rw [ite_eq_left same,same]
    · rw [ite_eq_right same]
  unfold SectorLisp.X86.setReg;rw [registers]

theorem fullCompile_apply_read_source_classified_native_body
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
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (fullImageSourceScanEvents semantic.eval.world.keys result.consumed) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*semantic.eval.data.next) result.token ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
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
      final.bus.machine.arch.regs .cx=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      lookupLabel image.labels (if result.token=[40] then 8 else 12)=.ok target ∧
      final.bus.machine.arch.regs .di-final.bus.machine.arch.regs .cx+1=BitVec.ofNat 16 (result.token.length+1) ∧
      nextSemantic=AssemblyConcrete.readerOutput (AssemblyReader.scanState fullImageReaderContext (AssemblyConcrete.readerInput semantic) result) ∧
      afterWorld=(AssemblyReader.scanState fullImageReaderContext (AssemblyConcrete.readerInput semantic) result).eval.world ∧
      fullImageSourceScanEvents semantic.eval.world.keys result.consumed=
        AssemblyReader.scanEvents fullImageReaderContext (AssemblyConcrete.readerInput semantic) result := by
  dsimp only
  obtain ⟨returned,firstEvents,firstCount,finalCursor,firstRun,_,firstBios,returnedPre,returnedKeyboard,returnedToken,
    returnedIp,returnedSp,returnedDl,returnedBp,returnedBuffer,returnedBoundary,returnedWords,returnedQuiet,
    nonempty,lastKey,consumed,bounded,suffix,returnedDi,opening,closing,frontier⟩ :=
    fullCompile_apply_read_source_classified_token_return auxiliary world profiles haltProfile waitProfile
      compiled pre keyboard stub data source kind functionWord argumentWord entry nativeReserve bufferRoom worldIdentity observed platform quiet
  let afterWorld := {world with keys:=result.remaining,teletype:=world.teletype++fullImageSourceScanRequests semantic.eval.world.keys result.consumed}
  let nextSemantic := {semantic with eval:={semantic.eval with cache:=result.cache.word,world:=afterWorld}}
  have returnedView : SectorLisp.X86.setReg returned.bus.machine.arch .bp (returned.bus.machine.arch.regs .bp)=returned.bus.machine.arch :=
    native_body_setReg_self _ _
  have resourceView : FullImageExecutionPre image nextSemantic
      (SectorLisp.X86.setReg returned.bus.machine.arch .bp (returned.bus.machine.arch.regs .bp)) limit reserve := by
    rw [returnedView];exact returnedPre
  have boundary : FullImageStackBoundary returned.bus.machine.arch := by
    change SectorLisp.X86.loadWord returned.bus.machine.arch .ds 0xfffc=BitVec.ofNat 16 16416
    rw [returnedBoundary];exact fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨target,native,final,secondEvents,found,secondRun,_,_,secondBios,_,finalIp,registers,memory,segments,
    finalPre,finalToken,finalWords,finalQuiet,finalKeyboard⟩ :=
    fullCompile_read_dispatch_native_guard_bounded_events afterWorld profiles haltProfile waitProfile compiled resourceView
      returnedKeyboard returnedIp returnedToken boundary (by omega) platform {returnedQuiet with inputs:=rfl}
  have finalBp : final.bus.machine.arch.regs .bp=returned.bus.machine.arch.regs .bp := congrFun registers .bp
  have finalView : SectorLisp.X86.setReg final.bus.machine.arch .bp (returned.bus.machine.arch.regs .bp)=final.bus.machine.arch := by
    rw [←finalBp];exact native_body_setReg_self _ _
  rw [finalView] at finalPre
  have finalDi : final.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*semantic.eval.data.next+result.token.length) :=
    (congrFun registers .di).trans returnedDi
  have destination : final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell nextSemantic.eval.data.next+BitVec.ofNat 16 result.token.length := by
    rw [finalDi,SectorLisp.X86.encodeCell];exact (BitVec.ofNat_add_ofNat _ _).symm
  have finalResourceView : FullImageExecutionPre image nextSemantic
      (SectorLisp.X86.setReg final.bus.machine.arch .bp (final.bus.machine.arch.regs .bp)) limit reserve := by
    rw [native_body_setReg_self];exact finalPre
  have indices := fullImage_read_token_intern_indices finalResourceView destination
  have chosen : lookupLabel image.labels (if result.token=[40] then 8 else 12)=.ok target := by
    by_cases tokenOpening : result.token=[40]
    · have character := opening.mpr tokenOpening
      simpa only [ite_eq_left character,ite_eq_left tokenOpening] using found
    · have character : ¬SectorLisp.X86.readByteReg returned.bus.machine.arch .al=40 := fun h => tokenOpening (opening.mp h)
      simpa only [ite_eq_right character,ite_eq_right tokenOpening] using found
  have finalOpening : SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ result.token=[40] := by
    unfold SectorLisp.X86.readByteReg;rw [registers];exact opening
  have finalClosing : SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ result.token=[41] := by
    unfold SectorLisp.X86.readByteReg;rw [registers];exact closing
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending := by
    unfold SectorLisp.X86.readByteReg;rw [registers];exact returnedDl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (finalWords offset).trans (returnedWords offset above bound)
  have finalBuffer : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact returnedBuffer
  have finalBoundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact returnedBoundary
  have bios := SectorLisp.X86.bios_execution_append firstBios secondBios
  simp only [List.append_nil] at bios
  refine ⟨target,final,firstEvents++secondEvents,firstCount+6,finalCursor,RunControl.steps_trans firstRun secondRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalKeyboard,finalToken,finalIp,
    (congrFun registers .sp).trans returnedSp,finalDl,finalBp.trans returnedBp,finalBuffer,finalBoundary,words,
    {finalQuiet with inputs:=finalQuiet.inputs.trans returnedQuiet.inputs},nonempty,lastKey,consumed,bounded,suffix,
    finalDi,finalOpening,finalClosing,indices.1,chosen,indices.2,?_,?_,?_⟩
  · dsimp only [nextSemantic,afterWorld,AssemblyConcrete.readerOutput,AssemblyReader.scanState,AssemblyConcrete.readerInput,
      AssemblyReader.scanRequests,fullImageSourceScanRequests]
    rw [worldIdentity]
  · dsimp only [afterWorld,AssemblyReader.scanState,AssemblyConcrete.readerInput,AssemblyReader.scanRequests,fullImageSourceScanRequests]
    rw [worldIdentity]
  · rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_classified_native_body
