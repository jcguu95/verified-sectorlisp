import SlispCompiler.Correctness.FullImageGetTokenRead8ClassifiedSourceFiniteReturnEvents
import SlispCompiler.Correctness.FullImageRead8ListTailSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual native8 CALL9, finite original scanToken and E9 reach raw291 in
   one ordinary trace with exact observations and complete represented resources.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_read8_classified_source_getList_entry_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve caller : Nat} {keyboardCursor : Word}
    {keys : List SectorLisp.X86.BiosKey} {result : SectorLisp.X86.TokenScanResult}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 14≤reserve) (found8 : lookupLabel image.labels 8=.ok caller)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (caller+12))
    (stackSafe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+2≤(before.bus.machine.arch.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+keys.length+2<65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+keys.length+1≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (input : world.keys=keys)
    (observed : SectorLisp.X86.scanToken (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) [] keys=some result)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    let afterWorld := {world with keys:=result.remaining,teletype:=world.teletype++fullImageSourceScanRequests keys result.consumed}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=result.cache.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (fullImageSourceScanEvents keys result.consumed) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*semantic.eval.data.next) result.token ∧
      final.bus.machine.arch.ip=291 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧ final.bus.machine.arch.regs .bp=result.cache.word ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      0<result.token.length ∧ keys[result.consumed-1]?=some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*semantic.eval.data.next+result.token.length) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ result.token=[40]) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ result.token=[41]) ∧
      final.bus.machine.arch.regs .cx=SectorLisp.X86.encodeCell semantic.eval.data.next := by
  dsimp only
  obtain ⟨middle,firstEvents,count,finalCursor,firstRun,firstCore,firstBios,middlePre,middleKeyboard,token,ip,sp,dl,bp,
    buffer,boundary,words,firstQuiet,nonempty,lastKey,consumed,bounded,suffix,diExact,opening,closing,cx⟩ :=
    fullCompile_getToken_read8_classified_source_finite_return_events auxiliary world profiles haltProfile waitProfile
      compiled pre keyboard covered found8 entry stackSafe scratchRoom bufferRoom input observed platform quiet
  obtain ⟨final,tailEvents,tailRun,_,_,tailBios,arch,finalPre,finalKeyboard,frame,tailQuiet⟩ :=
    fullCompile_read8_list_tail_source_events _ profiles haltProfile waitProfile compiled middlePre middleKeyboard
      found8 ip platform {firstQuiet with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append firstBios tailBios
  simp only [List.append_nil] at bios
  have finalToken : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*semantic.eval.data.next) result.token := by
    refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside;rw [frame.memory,frame.segments];exact token.bytes i inside
    · rw [frame.memory,frame.segments];exact token.terminator
  have finalBuffer : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    rw [arch];exact buffer
  have finalBoundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    rw [arch];exact boundary
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (frame.stackWord offset).trans (words offset above bound)
  exact ⟨final,firstEvents++tailEvents,count+1,finalCursor,RunControl.steps_trans firstRun tailRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalKeyboard,finalToken,(by rw [arch];rfl),
    (by rw [arch];exact sp),(by rw [arch];exact dl),(by rw [arch];exact bp),finalBuffer,finalBoundary,callerWords,
    {tailQuiet with inputs:=tailQuiet.inputs.trans firstQuiet.inputs},nonempty,lastKey,consumed,bounded,suffix,
    (by rw [arch];exact diExact),(by rw [arch];exact opening),(by rw [arch];exact closing),(by rw [arch];exact cx)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read8_classified_source_getList_entry_events
