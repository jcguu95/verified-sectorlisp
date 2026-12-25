/- A terminal original-key decision reaches actual NUL/XCHG/RET and returns
   the represented token under the original live domain. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGetTokenKeyboardDecisionBufferSourceEvents
import SlispCompiler.Correctness.FullImageRead22FinishProtectedCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

private theorem token_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have registers : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r
    by_cases same : r=reg
    · rw [ite_eq_left same,same]
    · rw [ite_eq_right same]
  unfold SectorLisp.X86.setReg
  rw [registers]

theorem FullImageTokenKeyboardDomain.finish_source_events
    (queued auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve allowance : Nat}
    {world : SectorLisp.X86.BiosWorld} {cursor : Word} {token : List Byte}
    {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before.bus.machine.arch
      limit reserve target scratch world cursor token (allowance+1))
    (available : world.keys=key::remaining)
    (stop : SectorLisp.X86.tokenDecisionTarget (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)
      (SectorLisp.X86.normalizeEchoByte key.ascii)≠88)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (prefetchCursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    let requests := AssemblyReader.keyRequests fullImageReaderContext key
    let afterWorld := {world with keys:=remaining,teletype:=world.teletype++requests}
    let nextSemantic := {semantic with eval:={semantic.eval with cache:=key.word,world:=afterWorld}}
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world afterWorld
        (AssemblyReader.keyEvents fullImageReaderContext key) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .bp=key.word ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.normalizeEchoByte key.ascii ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit (reserve+2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch afterWorld (cursor+2) := by
  dsimp only
  obtain ⟨_,middle,firstEvents,_,finishFound,firstRun,_,firstBios,middleIp,middleSp,middleAx,middleBp,_,middleDl,
    middleRegs,middlePre,middleToken,middleWords,middleKeyboard,_,middleBuffer,middleBoundary,middleQuiet⟩ :=
    fullCompile_getToken_keyboard_decision_buffer_source_events queued auxiliary world profiles haltProfile waitProfile
      compiled domain.resources domain.keyboard domain.keyboard.stub domain.found domain.entry domain.tokenRep available
      domain.high domain.covered queue prefetchCursor oddQueued platform ready
  have middleEntry : middle.bus.machine.arch.ip=BitVec.ofNat 16 (target+40) := by
    simpa only [ite_eq_right stop] using middleIp
  have middleView : SectorLisp.X86.setReg middle.bus.machine.arch .bp key.word=middle.bus.machine.arch := by
    rw [←middleBp];exact token_setReg_self _ _
  have pre : FullImageExecutionPre image
      {semantic with eval:={semantic.eval with cache:=key.word,world:={world with keys:=remaining,teletype:=world.teletype++AssemblyReader.keyRequests fullImageReaderContext key}}}
      (SectorLisp.X86.setReg middle.bus.machine.arch .bp key.word) limit reserve := by
    rw [middleView];exact middlePre
  have middleDi := middleRegs .di (by decide) (by decide) (by decide) (by decide)
  have destination := middleDi.trans domain.destination
  have heapScratch : 32768+4*semantic.eval.data.next≤(middle.bus.machine.arch.regs .di).toNat := by
    rw [middleDi];exact domain.heapScratch
  have safe : (middle.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [middleDi,middleBuffer];have h := domain.buffer;omega
  have below : (middle.bus.machine.arch.regs .di).toNat<65532 := by
    rw [destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h := domain.room;omega)]
    have h := domain.room;omega
  obtain ⟨final,secondEvents,secondRun,_,_,secondBios,ip,sp,di,ax,si,bp,dl,_,resources,tokenPost,
    buffer,boundary,words,quiet,keyboard⟩ :=
    fullCompile_read22_finish_protected_cache_view_events
      {world with keys:=remaining,teletype:=world.teletype++AssemblyReader.keyRequests fullImageReaderContext key}
      profiles haltProfile waitProfile compiled pre middleKeyboard finishFound middleEntry middleToken destination heapScratch safe
      (by rw [middleSp];exact domain.upper) below platform {middleQuiet with inputs:=rfl}
  have finalBp := bp.trans middleBp
  have finalView : SectorLisp.X86.setReg final.bus.machine.arch .bp key.word=final.bus.machine.arch := by
    rw [←finalBp];exact token_setReg_self _ _
  rw [finalView] at resources
  have caller : SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp)=
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [middleSp]
    exact middleWords _ (Nat.le_refl _) (by have h := domain.upper;omega)
  have combined := SectorLisp.X86.bios_execution_append firstBios secondBios
  simp only [List.append_nil] at combined
  exact ⟨final,firstEvents++secondEvents,_,RunControl.steps_trans firstRun secondRun,
    SectorLisp.X86.bios_execution_steps combined,combined,ip.trans caller,
    sp.trans (congrArg (fun x : Word => x+2) middleSp),di.trans middleDi,
    ax.trans (middleRegs .si (by decide) (by decide) (by decide) (by decide)),si.trans middleAx,
    finalBp,dl.trans middleDl,resources,tokenPost,buffer.trans middleBuffer,boundary.trans middleBoundary,
    fun offset above bounded => (words offset bounded).trans (middleWords offset above bounded),
    {quiet with inputs:=quiet.inputs.trans middleQuiet.inputs},keyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.finish_source_events
