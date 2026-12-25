import SlispCompiler.Correctness.FullImageListNonclosingObjectCallSourceEvents
import SlispCompiler.Correctness.FullImageReadDispatchNativeGuardEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem list_object_native_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have registers : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r
    by_cases same : r=reg
    · rw [ite_eq_left same,same]
    · rw [ite_eq_right same]
  unfold SectorLisp.X86.setReg;rw [registers]
/- Nonclosing291/293/295 and185/187/patch/native guard enter the existing
   source token's actual native8/12 body, with real return298.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_nonclosing_object_native_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve scratch : Nat}
    {token : List Byte} {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 2+childReserve≤reserve) (entry : before.bus.machine.arch.ip=291)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (openingClass : SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 ↔ token=[40])
    (closingClass : SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 ↔ token=[41])
    (nonclosing : token≠[41])
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+2≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels (if token=[40] then 8 else 12)=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 9 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=298 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨called,callEvents,callRun,callCore,callBios,callIp,callSp,saved,callRegs,callPre,callToken,
    callKeyboard,callBuffer,callBoundary,callWords,callQuiet⟩ :=
    fullCompile_list_nonclosing_object_call_source_events world profiles haltProfile waitProfile compiled pre keyboard covered entry
      tokenRep high closingClass nonclosing platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have decremented := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
  have actualSafe : (SectorLisp.X86.loadWord called.bus.machine.arch .ds 0xfffc).toNat≤(called.bus.machine.arch.regs .sp).toNat := by
    rw [callBoundary,callSp]
    change (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤
      (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat
    rw [decremented];omega
  have view : FullImageExecutionPre image semantic
      (SectorLisp.X86.setReg called.bus.machine.arch .bp (called.bus.machine.arch.regs .bp)) limit childReserve := by
    rw [list_object_native_setReg_self];exact callPre
  obtain ⟨target,native,final,guardEvents,found,guardRun,guardLength,guardCore,guardBios,nativeIp,finalIp,
    guardRegs,guardMemory,guardSegments,finalPre,finalToken,guardWords,finalQuiet,finalKeyboard⟩ :=
    fullCompile_read_dispatch_native_guard_events world profiles haltProfile waitProfile compiled view callKeyboard callIp callToken actualSafe
      platform {callQuiet with inputs:=rfl}
  have finalBp := congrFun guardRegs .bp
  have finalView : SectorLisp.X86.setReg final.bus.machine.arch .bp (called.bus.machine.arch.regs .bp)=final.bus.machine.arch := by
    rw [←finalBp];exact list_object_native_setReg_self _ _
  rw [finalView] at finalPre
  have callAl : SectorLisp.X86.readByteReg called.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,callRegs .ax (by decide)]
  have selected : lookupLabel image.labels (if token=[40] then 8 else 12)=.ok target := by
    by_cases opening : token=[40]
    · have byte := openingClass.mpr opening
      simpa only [callAl,byte,opening,↓reduceIte] using found
    · have byte : ¬SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 := fun h => opening (openingClass.mp h)
      simpa only [callAl,byte,opening,↓reduceIte] using found
  have registers (reg : SectorLisp.X86.Reg) (notSp : reg≠.sp) := (congrFun guardRegs reg).trans (callRegs reg notSp)
  have buffer : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    unfold SectorLisp.X86.loadWord;rw [guardMemory,guardSegments];exact callBuffer
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    unfold SectorLisp.X86.loadWord;rw [guardMemory,guardSegments];exact callBoundary
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=298 := by
    rw [guardRegs];exact (guardWords _).trans saved
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (guardWords offset).trans (callWords offset above bounded)
  have bios := SectorLisp.X86.bios_execution_append callBios guardBios
  simp only [List.nil_append] at bios
  exact ⟨target,final,callEvents++guardEvents,selected,RunControl.steps_trans callRun guardRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalIp,by rw [guardRegs];exact callSp,finalSaved,registers,finalPre,
    finalToken,finalKeyboard,buffer,boundary,words,{finalQuiet with inputs:=finalQuiet.inputs.trans callQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_nonclosing_object_native_source_events
