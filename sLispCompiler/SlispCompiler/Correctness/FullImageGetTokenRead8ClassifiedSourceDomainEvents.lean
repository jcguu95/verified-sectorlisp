/- Actual raw182 CALL, patch, live guard, initial LOOK and source keyboard
   domain. No initial-data or successful-history oracle. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenRead8LiveInitializationSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenScannerProtectedSourceEvents
import SlispCompiler.Correctness.FullImageRead20StoreProvenance
import SlispCompiler.Correctness.FullImageGetTokenClassifiedPrefix
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_getToken_read8_classified_source_domain_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve allowance caller : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 14≤reserve) (found8 : lookupLabel image.labels 8=.ok caller)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (caller+12))
    (stackSafe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+2≤(before.bus.machine.arch.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+allowance+2<65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+allowance+1≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (queued : Bool),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps
        (5+(if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 4 else 9))
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution
        (5+(if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then 4 else 9))
        before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageTokenKeyboardDomain image semantic final.bus.machine.arch limit (reserve-2) target
        (32768+4*semantic.eval.data.next) world keyboardCursor
        (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) []) allowance ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (caller+15) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if queued then [0x31] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)) ∧
      (queued=true → target%2=1) ∧ FullImageNativeEventReady before final ∧
      FullImageTokenClassifiedPrefix (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
        (SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) []) ∧
      (32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat →
        (BitVec.ofNat 8 (final.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl) := by
  obtain ⟨nativeTarget,middle,firstEvents,found9,found20,firstRun,_,firstBios,middlePre,middleIp,middleDi,middleToken,
    middleSp,middleDl,middleSaved,_,middleBuffer,middleBoundary,middleWords,queue,cursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_getToken_read8_live_initialization_source_events world profiles haltProfile waitProfile compiled pre keyboard
      covered found8 entry stackSafe platform quiet
  let scratch := 32768+4*semantic.eval.data.next
  have capacity : semantic.eval.data.next<8192 := by omega
  have middleNat : (middle.bus.machine.arch.regs .di).toNat=scratch := by
    rw [middleDi,SectorLisp.X86.encodeCell_toNat capacity]
  have middleDestination : middle.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+([] : List Byte).length) := by
    simpa only [List.length_nil,Nat.add_zero,SectorLisp.X86.encodeCell,scratch] using middleDi
  have safe : (middle.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [middleNat,middleBuffer];change scratch+allowance+1≤_ at bufferRoom;omega
  let initialQueued : Bool := if (nativeTarget+12)%2=0 then false else true
  have initialQueue : middle.bus.machine.prefetch.bytes=if initialQueued then [0x88] else [] := by
    rw [queue];unfold initialQueued;split <;> rfl
  have initialCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (nativeTarget+14+(if initialQueued then 1 else 0)) := by
    rw [cursor];unfold initialQueued;split <;> rfl
  have initialOdd : initialQueued=true → (nativeTarget+14)%2=1 := by
    unfold initialQueued;split
    · intro impossible;cases impossible
    · intro _;omega
  obtain ⟨target,final,secondEvents,found21,secondRun,_,secondBios,finalIp,finalPre,finalToken,finalDi,finalDl,lookSaved,
    finalRegs,finalWords,finalBuffer,finalBoundary,finalQueue,finalCursor,finalReady,_,finalKeyboard⟩ :=
    fullCompile_getToken_scanner_protected_source_events initialQueued world profiles haltProfile waitProfile compiled middlePre
      middleKeyboard middleStub found20 middleIp middleToken middleDestination
      (by simp only [List.length_nil,Nat.add_zero];omega)
      (by rw [middleNat];exact Nat.le_refl _) safe (by rw [middleNat];dsimp only [scratch];omega)
      initialQueue initialCursor initialOdd platform {middleReady with inputs:=rfl}
  rw [middleDl] at finalToken finalDi finalQueue finalCursor secondBios lookSaved
  let token := SectorLisp.X86.appendTokenByte (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) []
  have tokenLength : token.length≤1 := by
    unfold token SectorLisp.X86.appendTokenByte;split
    · simp only [List.length_nil];omega
    · simp only [List.nil_append,List.length_singleton];omega
  have finalNat : (final.bus.machine.arch.regs .di).toNat=scratch+token.length := by
    change final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length) at finalDi
    rw [finalDi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by dsimp only [scratch];omega)]
  have finalSp := (finalRegs .sp (by decide) (by decide) (by decide)).trans middleSp
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have h := pre.room.lower;omega
  have spNat : (final.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [finalSp];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have buffer := finalBuffer.trans middleBuffer
  have boundary := finalBoundary.trans middleBoundary
  have domain : FullImageTokenKeyboardDomain image semantic final.bus.machine.arch limit (reserve-2) target scratch world keyboardCursor token allowance := by
    refine ⟨finalPre,(by omega),finalKeyboard,found21,finalIp,finalToken,(by dsimp only [scratch];omega),finalDi,?_,?_,?_,?_⟩
    · rw [finalNat];dsimp only [scratch];omega
    · dsimp only [scratch];omega
    · rw [finalNat,buffer];change scratch+allowance+1≤_ at bufferRoom;omega
    · rw [spNat];have h := pre.room.upper;omega
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (caller+15) := by
    rw [finalRegs .sp (by decide) (by decide) (by decide)]
    exact (finalWords (middle.bus.machine.arch.regs .sp) (by have h:=middlePre.room.upper;omega)).trans middleSaved
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (finalWords offset bounded).trans (middleWords offset above bounded)
  obtain ⟨actual20,actual20Found,_,_,actual21Found⟩ := fullCompile_read20_store_bytes compiled
  have equal20 : actual20=nativeTarget+14 := by rw [found20] at actual20Found;exact (Except.ok.inj actual20Found).symm
  subst actual20
  have equal21 : target=nativeTarget+14+26 := by rw [found21] at actual21Found;exact Except.ok.inj actual21Found
  have parity : (nativeTarget+14)%2=target%2 := by omega
  let queued : Bool := if (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 then false else if (nativeTarget+14)%2=0 then false else true
  have outputQueue : final.bus.machine.prefetch.bytes=if queued then [0x31] else [] := by
    rw [finalQueue]
    by_cases space : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 <;>
      by_cases even : (nativeTarget+14)%2=0 <;> simp only [queued,space,even,ite_true,ite_false,Bool.false_eq_true]
  have outputCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)) := by
    rw [finalCursor]
    by_cases space : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32 <;>
      by_cases even : (nativeTarget+14)%2=0 <;> simp only [queued,space,even,ite_true,ite_false,Bool.false_eq_true]
  have outputOdd : queued=true → target%2=1 := by
    unfold queued;split
    · intro impossible;cases impossible
    · split
      · intro impossible;cases impossible
      · intro _;omega
  have bios := SectorLisp.X86.bios_execution_append firstBios secondBios
  simp only [List.nil_append] at bios
  exact ⟨target,final,firstEvents++secondEvents,queued,RunControl.steps_trans firstRun secondRun,
    SectorLisp.X86.bios_execution_steps bios,bios,domain,finalSp,finalDl.trans middleDl,saved,buffer,boundary,words,
    outputQueue,outputCursor,outputOdd,middleReady.trans finalReady,FullImageTokenClassifiedPrefix.initial _,lookSaved⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_read8_classified_source_domain_events
