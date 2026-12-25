/- Actual original-key decision followed by protected LOOK closes the next
   finite keyboard domain. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenKeyboardDecisionBufferSourceEvents
import SlispCompiler.Correctness.FullImageGetTokenScannerProtectedSourceEvents
import SlispCompiler.Correctness.FullImageRead20StoreProvenance
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086 SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem FullImageTokenKeyboardDomain.repeat_source_events
    (queued auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before : InputControl.State SectorLisp.Intel8086.Memory} {target scratch limit reserve allowance : Nat}
    {world : BiosWorld} {cursor : SectorLisp.X86.Word} {token : List SectorLisp.X86.Byte} {key : BiosKey} {remaining : List BiosKey}
    {environment : InterruptLifecycle.Environment SectorLisp.Intel8086.Memory}
    (compiled : Full.compile text=.ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before.bus.machine.arch
      limit reserve target scratch world cursor token (allowance+1))
    (available : world.keys=key::remaining)
    (loop : tokenDecisionTarget (readByteReg before.bus.machine.arch .dl) (normalizeEchoByte key.ascii)=88)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (prefetchCursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    let fresh := normalizeEchoByte key.ascii
    let requests := AssemblyReader.keyRequests fullImageReaderContext key
    let afterWorld := {world with keys:=remaining,teletype:=world.teletype++requests}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=key.word,world:=afterWorld}}
    let nextToken := appendTokenByte fresh token
    ∃ (final : InputControl.State SectorLisp.Intel8086.Memory) (events : List RunControl.Event) (count : Nat) (followingQueued : Bool),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (AssemblyReader.keyEvents fullImageReaderContext key) ∧
      FullImageTokenKeyboardDomain image nextSemantic final.bus.machine.arch
        limit reserve target scratch afterWorld (cursor+2) nextToken allowance ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .bp=key.word ∧
      readByteReg final.bus.machine.arch .dl=fresh ∧
      (32<fresh.toNat → (BitVec.ofNat 8 (final.bus.machine.arch.regs .si).toNat : SectorLisp.X86.Byte)=fresh) ∧
      loadWord final.bus.machine.arch .ds 0xfffe=loadWord before.bus.machine.arch .ds 0xfffe ∧
      loadWord final.bus.machine.arch .ds 0xfffc=loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : SectorLisp.X86.Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        loadWord final.bus.machine.arch .ss offset=loadWord before.bus.machine.arch .ss offset) ∧
      loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
        loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.prefetch.bytes=(if followingQueued then [0x31] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if followingQueued then 1 else 0)) ∧
      (followingQueued=true → target%2=1) ∧ FullImageNativeEventReady before final := by
  dsimp only
  obtain ⟨next,middle,firstEvents,nextFound,_,firstRun,_,firstBios,middleIp,middleSp,_,middleBp,_,middleDl,
    middleRegs,middlePre,middleToken,middleWords,middleKeyboard,_,middleBuffer,middleBoundary,middleQuiet⟩ :=
    fullCompile_getToken_keyboard_decision_buffer_source_events queued auxiliary world profiles haltProfile waitProfile
      compiled domain.resources domain.keyboard domain.keyboard.stub domain.found domain.entry domain.tokenRep available
      domain.high domain.covered queue prefetchCursor oddQueued platform ready
  have middleEntry : middle.bus.machine.arch.ip=BitVec.ofNat 16 next := by
    simpa only [loop,ite_true] using middleIp
  have middleDi : middle.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di :=
    middleRegs .di (by decide) (by decide) (by decide) (by decide)
  have beforeNat : (before.bus.machine.arch.regs .di).toNat=scratch+token.length := by
    rw [domain.destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h := domain.room;omega)]
  have room : scratch+token.length+1<65536 := by have h := domain.room;omega
  have safe : (middle.bus.machine.arch.regs .di).toNat≤(loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [middleDi,middleBuffer];have h := domain.buffer;omega
  have below : (middle.bus.machine.arch.regs .di).toNat<65532 := by
    rw [middleDi,beforeNat];have h := domain.room;omega
  have heapScratch : 32768+4*semantic.eval.data.next≤(middle.bus.machine.arch.regs .di).toNat := by
    rw [middleDi];exact domain.heapScratch
  obtain ⟨actual,final,secondEvents,actualFound,secondRun,_,secondBios,finalIp,finalPre,finalToken,finalDi,finalDl,saved,
    finalRegs,finalWords,finalBuffer,finalBoundary,finalQueue,finalCursor,finalReady,_,finalKeyboard⟩ :=
    fullCompile_getToken_scanner_protected_source_events false
      {world with keys:=remaining,teletype:=world.teletype++AssemblyReader.keyRequests fullImageReaderContext key}
      profiles haltProfile waitProfile compiled middlePre middleKeyboard middleKeyboard.stub nextFound middleEntry
      middleToken (middleDi.trans domain.destination) room heapScratch safe below
      middleQuiet.queue (by simpa only [middleEntry,Bool.false_eq_true,ite_false,Nat.add_zero] using middleQuiet.cursor)
      (by intro impossible;cases impossible) platform {middleQuiet.toNativeReady with inputs:=rfl}
  have actualEq : actual=target := by
    rw [domain.found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨nativeTarget,nativeFound,_,_,nativeKeyboard⟩ := fullCompile_read20_store_bytes compiled
  have nativeEq : nativeTarget=next := by
    rw [nextFound] at nativeFound;exact (Except.ok.inj nativeFound).symm
  subst nativeTarget
  have targetEq : target=next+26 := by
    rw [domain.found] at nativeKeyboard;exact Except.ok.inj nativeKeyboard
  have parity : next%2=target%2 := by omega
  rw [middleDl] at finalToken finalDi finalQueue finalCursor saved
  let nextToken := appendTokenByte (normalizeEchoByte key.ascii) token
  have lengths : token.length≤nextToken.length ∧ nextToken.length≤token.length+1 := by
    unfold nextToken appendTokenByte
    split
    · omega
    · simp only [List.length_append,List.length_singleton];omega
  change final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+nextToken.length) at finalDi
  have finalNat : (final.bus.machine.arch.regs .di).toNat=scratch+nextToken.length := by
    rw [finalDi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h := domain.room;omega)]
  have finalSp := (finalRegs .sp (by decide) (by decide) (by decide)).trans middleSp
  have finalBp := (finalRegs .bp (by decide) (by decide) (by decide)).trans middleBp
  have buffer := finalBuffer.trans middleBuffer
  have boundary := finalBoundary.trans middleBoundary
  have nextDomain : FullImageTokenKeyboardDomain image
      {semantic with eval:={semantic.eval with cache:=key.word,world:={world with keys:=remaining,teletype:=world.teletype++AssemblyReader.keyRequests fullImageReaderContext key}}}
      final.bus.machine.arch limit reserve target scratch
      {world with keys:=remaining,teletype:=world.teletype++AssemblyReader.keyRequests fullImageReaderContext key}
      (cursor+2) nextToken allowance := by
    refine ⟨finalPre,domain.covered,finalKeyboard,domain.found,finalIp,finalToken,domain.high,finalDi,?_,?_,?_,?_⟩
    · change 32768+4*semantic.eval.data.next≤(final.bus.machine.arch.regs .di).toNat
      rw [finalNat];have h := domain.heapScratch;rw [beforeNat] at h;omega
    · have h := domain.room;omega
    · rw [finalNat,buffer];have h := domain.buffer;rw [beforeNat] at h;omega
    · rw [finalSp];exact domain.upper
  have words (offset : SectorLisp.X86.Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :=
    (finalWords offset bounded).trans (middleWords offset above bounded)
  have word : loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
      loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [finalSp]
    exact words _ (Nat.le_refl _) (by have h := domain.upper;omega)
  let followingQueued : Bool := if (normalizeEchoByte key.ascii).toNat≤32 then false else decide (target%2=1)
  have naturalQueue : final.bus.machine.prefetch.bytes=(if followingQueued then [0x31] else []) := by
    rw [finalQueue,parity]
    by_cases space : (normalizeEchoByte key.ascii).toNat≤32
    · simp only [followingQueued,ite_eq_left space,Bool.false_eq_true,ite_false]
    · by_cases even : target%2=0
      · have odd : ¬target%2=1 := by omega
        simp only [followingQueued,ite_eq_right space,ite_eq_left even,decide_eq_false odd,Bool.false_eq_true,ite_false]
      · have odd : target%2=1 := by omega
        simp only [followingQueued,ite_eq_right space,ite_eq_right even,decide_eq_true odd,ite_true]
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if followingQueued then 1 else 0)) := by
    rw [finalCursor,parity]
    by_cases space : (normalizeEchoByte key.ascii).toNat≤32
    · simp only [followingQueued,ite_eq_left space,Bool.false_eq_true,ite_false]
    · by_cases even : target%2=0
      · have odd : ¬target%2=1 := by omega
        simp only [followingQueued,ite_eq_right space,ite_eq_left even,decide_eq_false odd,Bool.false_eq_true,ite_false]
      · have odd : target%2=1 := by omega
        simp only [followingQueued,ite_eq_right space,ite_eq_right even,decide_eq_true odd,ite_true]
  have naturalOdd : followingQueued=true → target%2=1 := by
    intro observed
    by_cases space : (normalizeEchoByte key.ascii).toNat≤32
    · simp only [followingQueued,ite_eq_left space] at observed;cases observed
    · simpa only [followingQueued,ite_eq_right space,decide_eq_true_eq] using observed
  have combined := bios_execution_append firstBios secondBios
  simp only [List.append_nil] at combined
  exact ⟨final,firstEvents++secondEvents,_,followingQueued,RunControl.steps_trans firstRun secondRun,
    bios_execution_steps combined,combined,nextDomain,finalSp,finalBp,finalDl.trans middleDl,saved,
    buffer,boundary,words,word,naturalQueue,naturalCursor,naturalOdd,middleQuiet.toNativeReady.trans finalReady⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.repeat_source_events
