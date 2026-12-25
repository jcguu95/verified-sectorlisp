import SlispCompiler.Correctness.FullImageGetTokenEchoSingleSourceEvents
import SlispCompiler.Correctness.FullImagePutCharDispatchCacheViewEvents
import SlispCompiler.Correctness.FullImagePutLfCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual CR/LF echo preserves any token and original BP resource view.
   Aided by Muse Spark and Codex. -/
theorem fullImage_getToken_echo_lf_request_word {st : ArchitecturalState}
    (high : SectorLisp.X86.readByteReg st .ah=14) (low : SectorLisp.X86.readByteReg st .al=10) : st.regs .ax=0x0e0a := by
  apply BitVec.eq_of_toNat_eq
  have highNat := congrArg BitVec.toNat high
  have lowNat := congrArg BitVec.toNat low
  have bound := (st.regs .ax).isLt
  change ((st.regs .ax).toNat/256)%256=14 at highNat
  have lowMod : (st.regs .ax).toNat%256=10 := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      Bool.false_eq_true,ite_false,Nat.div_one,BitVec.toNat_ofNat,show (10 : Byte).toNat=10 by decide] using lowNat
  change (st.regs .ax).toNat<65536 at bound
  change (st.regs .ax).toNat=3594
  omega

theorem fullCompile_getToken_echo_cr_source_events
    (queued auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve scratch : Nat} {cache keyboardCursor : Word}
    {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (high : 32768≤scratch) (covered : 6≤reserve) (entry : before.bus.machine.arch.ip=149)
    (cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=13)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 13 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch,
          {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}]}
        [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch),
          .teletype {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧ final.bus.machine.arch.regs .dx=0x0e0a ∧
      (∀ reg,reg≠.ax → reg≠.dx → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch,
          {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}]} keyboardCursor ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨serviced,sEvents,sRun,_,sBios,sIp,sAl,_,sRegs,sPre,sToken,sWords,sKeyboard,sQuiet⟩ :=
    fullCompile_getToken_echo_request_source_events queued world profiles haltProfile waitProfile compiled pre keyboard tokenRep high covered entry
      queue cursor platform ready
  let afterCr := {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
  obtain ⟨dispatched,dEvents,dRun,_,_,_,dBios,_,dIp,dRegs,dMemory,dSegments,_,dPre,dWords,dReady,dQueue,dCursor⟩ :=
    fullCompile_put_char_dispatch_cache_view_events afterCr profiles haltProfile waitProfile compiled sPre sIp platform {sQuiet with inputs:=rfl}
  have crServiced : SectorLisp.X86.readByteReg serviced.bus.machine.arch .al=13 := sAl.trans cr
  have equal : (SectorLisp.X86.readByteReg serviced.bus.machine.arch .al==BitVec.ofNat 8 13)=true := by rw [crServiced];rfl
  simp only [equal,ite_true] at dIp dQueue dCursor
  have crDispatched : SectorLisp.X86.readByteReg dispatched.bus.machine.arch .al=13 := by
    unfold SectorLisp.X86.readByteReg;rw [dRegs];exact crServiced
  obtain ⟨linefeed,lEvent,lRun,_,_,lBios,_,lIp,lAl,_,lRegs,lMemory,lSegments,lPre,lWords,lReady,lQueue,lCursor⟩ :=
    fullCompile_put_lf_cache_view_events afterCr auxiliary profiles haltProfile waitProfile compiled dPre dIp crDispatched platform
      {dReady.fresh dQueue (dCursor.trans dIp.symm) with inputs:=rfl}
  have linefeedToken : SectorLisp.X86.TokenPrefixRep linefeed.bus.machine.arch scratch token := by
    refine ⟨sToken.bound,sToken.nonzero,?_⟩
    intro i inside;rw [lMemory,lSegments,dMemory,dSegments];exact sToken.bytes i inside
  have sp : linefeed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    (lRegs .sp (by decide)).trans ((congrFun dRegs .sp).trans (sRegs .sp (by decide)))
  obtain ⟨final,rEvents,rRun,_,rBios,rIp,rSp,rAx,rDx,rRegs,rPre,rToken,rWords,rKeyboard,rQuiet⟩ :=
    fullCompile_getToken_echo_single_source_events true afterCr profiles haltProfile waitProfile compiled lPre
      ((sKeyboard.memory_frame dMemory).memory_frame lMemory) linefeedToken high covered lIp
      (by rw [lAl];decide) (by rw [sp];exact upper) lQueue lCursor platform {lReady with inputs:=rfl}
  have bx : linefeed.bus.machine.arch.regs .bx=before.bus.machine.arch.regs .bx :=
    (lRegs .bx (by decide)).trans ((congrFun dRegs .bx).trans (sRegs .bx (by decide)))
  have page : SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bh=SectorLisp.X86.readByteReg before.bus.machine.arch .bh := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh];rw [bx]
  have color : SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bl=SectorLisp.X86.readByteReg before.bus.machine.arch .bl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh];rw [bx]
  have lfRequest : SectorLisp.X86.teletypeRequest linefeed.bus.machine.arch=
      {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10} := by
    change (⟨SectorLisp.X86.readByteReg linefeed.bus.machine.arch .al,SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bh,
      SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bl⟩ : SectorLisp.X86.TeletypeRequest)=
      ⟨10,SectorLisp.X86.readByteReg before.bus.machine.arch .bh,SectorLisp.X86.readByteReg before.bus.machine.arch .bl⟩
    rw [lAl,page,color]
  have combined := SectorLisp.X86.bios_execution_append
    (SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append sBios dBios) lBios) rBios
  have bios : SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch,
        {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}]}
      [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch),
        .teletype {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}] := by
    simpa only [afterCr,lfRequest,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using combined
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (lWords offset).trans ((dWords offset).trans (sWords offset above bound))
  have requestWord : (SectorLisp.X86.putCharRequestState linefeed.bus.machine.arch).regs .ax=0x0e0a :=
    fullImage_getToken_echo_lf_request_word (SectorLisp.X86.put_char_request_frame _).1
      ((SectorLisp.X86.readByteReg_write_paired linefeed.bus.machine.arch .ah 14).trans lAl)
  exact ⟨final,(sEvents++dEvents)++lEvent::rEvents,RunControl.steps_trans (RunControl.steps_trans sRun dRun) (.next lRun rRun),
    SectorLisp.X86.bios_execution_steps bios,bios,by rw [rIp,sp];exact words _ (Nat.le_refl _) (by omega),
    by rw [rSp,sp],rAx.trans ((lRegs .dx (by decide)).trans ((congrFun dRegs .dx).trans (sRegs .dx (by decide)))),
    rDx.trans requestWord,fun reg ax dx sp => (rRegs reg ax dx sp).trans ((lRegs reg ax).trans ((congrFun dRegs reg).trans (sRegs reg ax))),
    rPre,rToken,fun offset above bound => (rWords offset (by rw [sp];exact above) bound).trans (words offset above bound),
    by simpa only [afterCr,lfRequest,List.append_assoc,List.cons_append,List.nil_append] using rKeyboard,
    {rQuiet with inputs:=rQuiet.inputs.trans (lReady.inputs.trans (dReady.inputs.trans sQuiet.inputs))}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_echo_lf_request_word
#print axioms SlispCompiler.Correctness.fullCompile_getToken_echo_cr_source_events
