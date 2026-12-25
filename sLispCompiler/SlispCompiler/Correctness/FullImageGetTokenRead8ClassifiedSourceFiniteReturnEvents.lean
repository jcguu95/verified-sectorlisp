/- Original finite scanToken from actual raw182 to caller185, including
   keyboard/echo observations and full returned resources. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenRead8ClassifiedSourceDomainEvents
import SlispCompiler.Correctness.FullImageGetTokenOriginalClassifiedSourceScanEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_getToken_read8_classified_source_finite_return_events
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
      final.bus.machine.arch.ip=BitVec.ofNat 16 (caller+15) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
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
  obtain ⟨target,middle,firstEvents,queued,firstRun,_,firstBios,middleDomain,middleSp,middleDl,middleSaved,middleBuffer,
    middleBoundary,middleWords,middleQueue,middleCursor,middleOdd,middleReady,middleShape,middleSavedCharacter⟩ :=
    fullCompile_getToken_read8_classified_source_domain_events world profiles haltProfile waitProfile compiled pre keyboard
      covered found8 entry stackSafe scratchRoom bufferRoom platform quiet
  have domain : FullImageTokenKeyboardDomain image semantic middle.bus.machine.arch limit (reserve-2) target
      (32768+4*semantic.eval.data.next) world keyboardCursor
      (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl) []) keys.length := by
    rw [middleDl];exact middleDomain
  have middleObserved : SectorLisp.X86.scanToken (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl) [] keys=some result := by
    rw [middleDl];exact observed
  have shape : FullImageTokenClassifiedPrefix (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl)
      (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg middle.bus.machine.arch .dl) []) := by
    rw [middleDl];exact middleShape
  have savedCharacter : 32<(SectorLisp.X86.readByteReg middle.bus.machine.arch .dl).toNat →
      (BitVec.ofNat 8 (middle.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg middle.bus.machine.arch .dl := by
    rw [middleDl];exact middleSavedCharacter
  obtain ⟨final,secondEvents,secondCount,finalCursor,secondRun,_,secondBios,resources,keyboardOut,tokenOut,ip,sp,dl,bp,
    buffer,boundary,words,finalQuiet,nonempty,lastKey,consumed,bounded,suffix,diExact,opening,closing⟩ :=
    domain.original_classified_scan_source_events queued auxiliary profiles haltProfile waitProfile compiled input middleObserved shape savedCharacter
      middleQueue middleCursor middleOdd platform {middleReady with inputs:=rfl}
  have bios := SectorLisp.X86.bios_execution_append firstBios secondBios
  simp only [List.nil_append] at bios
  have reserveEq : reserve-2+2=reserve := Nat.sub_add_cancel (by omega)
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [sp,middleSp];exact BitVec.sub_add_cancel _ _
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have h := pre.room.lower;omega
  have middleNat : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [middleSp];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (words offset (by rw [middleNat];omega) bound).trans (middleWords offset above bound)
  exact ⟨final,firstEvents++secondEvents,
    (5+(if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 4 else 9))+secondCount,finalCursor,
    RunControl.steps_trans firstRun secondRun,SectorLisp.X86.bios_execution_steps bios,bios,
    (by rw [reserveEq] at resources;exact resources),keyboardOut,tokenOut,ip.trans middleSaved,finalSp,dl,bp,
    buffer.trans middleBuffer,boundary.trans middleBoundary,callerWords,
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleReady.inputs},nonempty,lastKey,consumed,bounded,suffix,diExact,opening,closing,resources.representation.runtime.evaluation.heap.frontier⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_read8_classified_source_finite_return_events
