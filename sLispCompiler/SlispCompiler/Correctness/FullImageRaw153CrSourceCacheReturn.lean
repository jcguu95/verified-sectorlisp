import SlispCompiler.Correctness.FullImagePutCharDispatchCacheViewEvents
import SlispCompiler.Correctness.FullImagePutLfCacheViewEvents
import SlispCompiler.Correctness.FullImageRaw149AnySourceCacheService
import SlispCompiler.Correctness.FullImagePutCharReturnCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual CR dispatch147, XOR toLF, natural queued B4, real second INT10/IRET,
then actual nonCR exchange/RET; no initial DataBytesLoaded or success history.
aided by Muse Spark and Codex. -/
theorem fullCompile_raw153_cr_source_cache_return
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve scratch : Nat} {cache keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch) (covered : 6≤reserve)
    (entry : before.bus.machine.arch.ip=153) (cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=13)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=19 ∧
      SectorLisp.X86.ArchitectureCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 10 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[⟨10,0,2⟩]} [.teletype ⟨10,0,2⟩] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧ final.bus.machine.arch.regs .dx=0x0e0a ∧
      (∀ reg,reg≠.ax → reg≠.dx → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with teletype:=world.teletype++[⟨10,0,2⟩]} keyboardCursor := by
  obtain ⟨dispatched,events1,run1,length1,cpu1,core1,bios1,arch1,ip1,regs1,memory1,segments1,direction1,pre1,words1,ready1,queue1,cursor1⟩ :=
    fullCompile_put_char_dispatch_cache_view_events world profiles haltProfile waitProfile compiled pre entry platform quiet
  have equal : (SectorLisp.X86.readByteReg before.bus.machine.arch .al==BitVec.ofNat 8 13)=true := by rw [cr];rfl
  simp only [equal] at ip1 queue1 cursor1
  have cr1 : SectorLisp.X86.readByteReg dispatched.bus.machine.arch .al=13 := by unfold SectorLisp.X86.readByteReg;rw [regs1];exact cr
  have fresh1 : FullImageGcRecursiveEventQuiet dispatched dispatched := {ready1.fresh queue1 (cursor1.trans ip1.symm) with inputs:=rfl}
  obtain ⟨lf,event2,run2,cpu2,core2,bios2,arch2,ip2,al2,ah2,regs2,memory2,segments2,pre2,words2,ready2,queue2,cursor2⟩ :=
    fullCompile_put_lf_cache_view_events world auxiliary profiles haltProfile waitProfile compiled pre1 ip1 cr1 platform fresh1
  have lfMemory : lf.bus.machine.arch.memory=before.bus.machine.arch.memory := memory2.trans memory1
  have lfSegments : lf.bus.machine.arch.segments=before.bus.machine.arch.segments := segments2.trans segments1
  have lfToken : SectorLisp.X86.TokenPrefixRep lf.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [lfMemory,lfSegments];exact tokenRep.bytes i inside
  obtain ⟨requested,serviced,event3,events3,requestRun,serviceRun,length3,run3,wholeLength3,core3,bios3,arch3,ip3,ax3,regs3,
    segments3,_,pre3,_,token3,boundary3,words3,quiet3,keyboard3⟩ :=
    fullCompile_raw149_any_source_cache_service true world profiles haltProfile waitProfile compiled pre2
      (keyboard.memory_frame lfMemory) lfToken high covered ip2 platform queue2 cursor2 {ready2 with inputs:=rfl}
  have sp2 : lf.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := (regs2 .sp (by decide)).trans (congrFun regs1 .sp)
  have sp3 : serviced.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := (regs3 .sp (by decide)).trans sp2
  have al3 : SectorLisp.X86.readByteReg serviced.bus.machine.arch .al=10 := by
    rw [arch3]
    change SectorLisp.X86.readByteReg (SectorLisp.X86.putCharRequestState lf.bus.machine.arch) .al=10
    exact (SectorLisp.X86.readByteReg_write_paired lf.bus.machine.arch .ah 14).trans al2
  have request : SectorLisp.X86.teletypeRequest lf.bus.machine.arch=⟨10,0,2⟩ := by
    have bx : lf.bus.machine.arch.regs .bx=2 := pre2.bx
    change (⟨SectorLisp.X86.readByteReg lf.bus.machine.arch .al,_,_⟩ : SectorLisp.X86.TeletypeRequest)=⟨10,0,2⟩
    rw [al2]
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,bx,Bool.false_eq_true,↓reduceIte,Nat.div_one]
    rfl
  rw [request] at bios3 keyboard3
  obtain ⟨final,events4,run4,length4,cpu4,core4,bios4,_,ip4,sp4,ax4,dx4,regs4,memory4,segments4,pre4,words4,quiet4⟩ :=
    fullCompile_put_char_return_cache_view_events {world with teletype:=world.teletype++[⟨10,0,2⟩]}
      profiles haltProfile waitProfile compiled pre3 ip3 (by rw [al3];decide) (by rw [sp3];exact upper) platform {quiet3 with inputs:=rfl}
  have sourceWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words4 offset).trans ((words3 offset (by rw [sp2];exact above) bounded).trans ((words2 offset).trans (words1 offset)))
  have tokenFinal : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨token3.bound,token3.nonzero,?_⟩
    intro i inside;rw [memory4,segments4];exact token3.bytes i inside
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    have first : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord serviced.bus.machine.arch .ds 0xfffe := by
      unfold SectorLisp.X86.loadWord;rw [memory4,segments4]
    have last : SectorLisp.X86.loadWord lf.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
      unfold SectorLisp.X86.loadWord;rw [lfMemory,lfSegments]
    exact first.trans (boundary3.trans last)
  have bios : SectorLisp.X86.BiosExecution 10 before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++[⟨10,0,2⟩]} [.teletype ⟨10,0,2⟩] := by
    simpa using SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append bios1 bios2)
      (SectorLisp.X86.bios_execution_append bios3 bios4)
  exact ⟨final,_,RunControl.steps_trans run1 (.next run2 (RunControl.steps_trans run3 run4)),
    by simp only [List.length_append,length1,List.length_cons,wholeLength3,length4],SectorLisp.X86.bios_execution_steps bios,bios,
    by rw [ip4,sp3];exact (words3 _ (by rw [sp2];exact Nat.le_refl _) (by omega)).trans ((words2 _).trans (words1 _)),
    sp4.trans (congrArg (fun sp : Word => sp+2) sp3),
    ax4.trans ((regs3 .dx (by decide)).trans ((regs2 .dx (by decide)).trans (congrFun regs1 .dx))),
    by rw [dx4,ax3,al2];rfl,
    by intro reg ax dx sp;exact (regs4 reg ax dx sp).trans ((regs3 reg ax).trans ((regs2 reg ax).trans (congrFun regs1 reg))),
    segments4.trans (segments3.trans lfSegments),pre4,tokenFinal,boundary,sourceWords,
    {quiet4 with inputs:=quiet4.inputs.trans (quiet3.inputs.trans (ready2.inputs.trans ready1.inputs))},keyboard3.memory_frame memory4⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_raw153_cr_source_cache_return
