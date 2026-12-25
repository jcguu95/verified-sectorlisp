import SlispCompiler.Correctness.FullImagePrintKeyboardFirmware
import SlispCompiler.Correctness.FullImagePutCharUniversalDispatchBiosEvents
import SlispCompiler.Correctness.FullImagePutCharSingleQueuedKeyboardEvents
import SlispCompiler.Correctness.FullImagePutLfBiosEvents
import SlispCompiler.Correctness.FullImagePrintEchoWord

/- Genuine CR/LF BIOS services, XOR147, retained MOV149 and actual caller RET.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_print_lf_echo_ax_word {st : ArchitecturalState}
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

theorem fullCompile_put_char_cr_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=149) (cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=13)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768) (floor : 3590≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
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
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch,
          {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}]} keyboardCursor := by
  obtain ⟨requested,event1,run1,cpu1,core1,bios1,arch1,ip1,ah1,al1,request1,regs1,segments1,memory1,flags1,pre1,data1,words1,queue1,cursor1,ready1⟩ :=
    fullCompile_put_char_request_bios_events_execution_resources world profiles haltProfile waitProfile compiled pre data entry platform quiet
  obtain ⟨serviced,events2,run2,count2,core2,bios2,arch2,ip2,regs2,segments2,flags2,pre2,data2,words2,quiet2,stub2⟩ :=
    fullCompile_put_char_interrupt_return_events_execution_resources world profiles haltProfile waitProfile compiled pre1 data1 (stub.memory_frame memory1) ip1 ah1 floor platform
      {ready1 with inputs:=rfl} queue1 cursor1
  have keyboard2 : FullImageKeyboardEnvironment serviced.bus.machine.arch
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]} keyboardCursor := by
    rw [arch2,←request1]
    exact fullCompile_print_teletype_keyboard compiled pre1 (by omega) (keyboard.memory_frame memory1)
  have cr2 : SectorLisp.X86.readByteReg serviced.bus.machine.arch .al=13 := by
    unfold SectorLisp.X86.readByteReg;rw [regs2];exact al1.trans cr
  let afterCr : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
  obtain ⟨dispatched,events3,run3,cpu3,core3,bios3,arch3,ip3,regs3,memory3,segments3,direction3,pre3,data3,words3,ready3,queue3,cursor3⟩ :=
    fullCompile_put_char_universal_dispatch_bios_events afterCr profiles haltProfile waitProfile compiled pre2 data2 ip2 platform {quiet2 with inputs:=rfl}
  have equal : (SectorLisp.X86.readByteReg serviced.bus.machine.arch .al==BitVec.ofNat 8 13)=true := by rw [cr2];rfl
  simp only [equal,ite_true] at ip3 queue3 cursor3
  have cr3 : SectorLisp.X86.readByteReg dispatched.bus.machine.arch .al=13 := by unfold SectorLisp.X86.readByteReg;rw [regs3];exact cr2
  have fresh3 : FullImageGcRecursiveEventQuiet dispatched dispatched :=
    {ready3.fresh queue3 (cursor3.trans ip3.symm) with inputs:=rfl}
  obtain ⟨linefeed,event4,run4,cpu4,core4,bios4,arch4,ip4,al4,ah4,regs4,memory4,segments4,pre4,data4,words4,ready4,queue4,cursor4⟩ :=
    fullCompile_put_lf_bios_events afterCr auxiliary profiles haltProfile waitProfile compiled pre3 data3 ip3 cr3 platform fresh3
  have sp4 : linefeed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    (regs4 .sp (by decide)).trans ((congrFun regs3 .sp).trans ((congrFun regs2 .sp).trans (regs1 .sp (by decide))))
  have upper4 : (linefeed.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp4];exact upper
  have stub4 : FullImageTeletypeStubLoaded linefeed.bus.machine.arch := (stub2.memory_frame memory3).memory_frame memory4
  obtain ⟨final,events5,run5,core5,bios5,ip5,sp5,ax5,dx5,regs5,segments5,pre5,data5,stub5,words5,quiet5,keyboard5⟩ :=
    fullCompile_put_char_single_queued_keyboard_events true afterCr profiles haltProfile waitProfile compiled pre4 data4 stub4 ((keyboard2.memory_frame memory3).memory_frame memory4) ip4
      (by rw [al4];decide) upper4 floor platform queue4 cursor4 {ready4 with inputs:=rfl}
  have lfRequest : SectorLisp.X86.teletypeRequest linefeed.bus.machine.arch=
      {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10} := by
    have bx : linefeed.bus.machine.arch.regs .bx=before.bus.machine.arch.regs .bx :=
      (regs4 .bx (by decide)).trans ((congrFun regs3 .bx).trans ((congrFun regs2 .bx).trans (regs1 .bx (by decide))))
    have page : SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bh=SectorLisp.X86.readByteReg before.bus.machine.arch .bh := by
      change BitVec.ofNat 8 ((linefeed.bus.machine.arch.regs .bx).toNat/256)=BitVec.ofNat 8 ((before.bus.machine.arch.regs .bx).toNat/256)
      rw [bx]
    have color : SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bl=SectorLisp.X86.readByteReg before.bus.machine.arch .bl := by
      change BitVec.ofNat 8 ((linefeed.bus.machine.arch.regs .bx).toNat/1)=BitVec.ofNat 8 ((before.bus.machine.arch.regs .bx).toNat/1)
      rw [bx]
    change (⟨SectorLisp.X86.readByteReg linefeed.bus.machine.arch .al,
      SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bh,SectorLisp.X86.readByteReg linefeed.bus.machine.arch .bl⟩ : SectorLisp.X86.TeletypeRequest)=
      ⟨10,SectorLisp.X86.readByteReg before.bus.machine.arch .bh,SectorLisp.X86.readByteReg before.bus.machine.arch .bl⟩
    rw [al4,page,color]

  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch,
        {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}]} keyboardCursor := by
    simpa only [lfRequest,afterCr,List.append_assoc,List.cons_append,List.nil_append] using keyboard5
  have bios : SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch,
        {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}]}
      [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch),
        .teletype {SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}] := by
    rw [request1] at bios2
    rw [lfRequest] at bios5
    have composed := SectorLisp.X86.bios_execution_append
      (SectorLisp.X86.bios_execution_append (.cpu cpu1 bios2) bios3)
      (SectorLisp.X86.bios_execution_append bios4 bios5)
    simpa only [afterCr,List.append_assoc,List.append_nil,List.nil_append,List.cons_append] using composed
  have sourceWord (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord linefeed.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [words4,words3]
    exact (words2 offset (by rw [regs1 .sp (by decide)];exact above) bounded).trans (words1 offset)
  have echo : (SectorLisp.X86.putCharRequestState linefeed.bus.machine.arch).regs .ax=0x0e0a :=
    fullImage_print_lf_echo_ax_word (SectorLisp.X86.put_char_request_frame _).1
      ((SectorLisp.X86.readByteReg_write_paired linefeed.bus.machine.arch .ah 14).trans al4)
  refine ⟨final,_,RunControl.steps_trans (.next run1 (.refl _)) (RunControl.steps_trans run2 (RunControl.steps_trans run3
    (RunControl.steps_trans (.next run4 (.refl _)) run5))),SectorLisp.X86.bios_execution_steps bios,bios,?_,?_,?_,dx5.trans echo,?_,
    segments5.trans (segments4.trans (segments3.trans (segments2.trans segments1))),pre5,data5,stub5,?_,
    {quiet5 with inputs:=quiet5.inputs.trans (ready4.inputs.trans (ready3.inputs.trans (quiet2.inputs.trans ready1.inputs)))},finalKeyboard⟩
  · rw [ip5,sp4];exact sourceWord _ (Nat.le_refl _) (by omega)
  · rw [sp5,sp4]
  · exact ax5.trans ((regs4 .dx (by decide)).trans ((congrFun regs3 .dx).trans ((congrFun regs2 .dx).trans (regs1 .dx (by decide)))))
  · intro reg ax dx sp;exact (regs5 reg ax dx sp).trans ((regs4 reg ax).trans ((congrFun regs3 reg).trans ((congrFun regs2 reg).trans (regs1 reg ax))))
  · intro offset above bounded;exact (words5 offset (by rw [sp4];exact above) bounded).trans (sourceWord offset above bounded)
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_put_char_cr_keyboard_events
