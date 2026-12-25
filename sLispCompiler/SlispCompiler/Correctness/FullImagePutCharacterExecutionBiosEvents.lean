import SlispCompiler.Correctness.FullImagePutCharCrExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePutCharSingleExecutionBiosEvents

/- Source putCharacter/characterRequests coincide with the genuine BIOS path.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_echo_ax_word {st : ArchitecturalState} {byte : Byte}
    (high : SectorLisp.X86.readByteReg st .ah=14) (low : SectorLisp.X86.readByteReg st .al=byte) :
    st.regs .ax=BitVec.ofNat 16 (0x0e00+byte.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have highNat := congrArg BitVec.toNat high
  have lowNat := congrArg BitVec.toNat low
  have bound := (st.regs .ax).isLt
  have byteBound := byte.isLt
  change ((st.regs .ax).toNat/256)%256=14 at highNat
  have lowMod : (st.regs .ax).toNat%256=byte.toNat := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      Bool.false_eq_true,ite_false,Nat.div_one,BitVec.toNat_ofNat] using lowNat
  change (st.regs .ax).toNat<65536 at bound
  change byte.toNat<256 at byteBound
  change (st.regs .ax).toNat=(3584+byte.toNat)%65536
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem fullImage_put_char_request_ax_word (st : ArchitecturalState) :
    (SectorLisp.X86.putCharRequestState st).regs .ax=BitVec.ofNat 16 (0x0e00+(SectorLisp.X86.readByteReg st .al).toNat) :=
  fullImage_echo_ax_word (SectorLisp.X86.put_char_request_frame st).1 (SectorLisp.X86.readByteReg_write_paired st .ah 14)

def fullImagePrintContext (st : ArchitecturalState) : AssemblyPrinter.PrintContext :=
  ⟨SectorLisp.X86.readByteReg st .bh,SectorLisp.X86.readByteReg st .bl⟩

theorem fullCompile_put_character_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=149)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768) (floor : 3590≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 13 else 7)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 13 else 7)
        before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  by_cases cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13
  · obtain ⟨final,events,run,core,bios,ip,sp,ax,dx,regs,segments,common,loaded,stubFinal,words,quietFinal⟩ :=
      fullCompile_put_char_cr_execution_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data stub entry cr upper floor platform quiet
    simp only [if_pos cr]
    have observed : SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
      have requests : AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)=
          [SectorLisp.X86.teletypeRequest before.bus.machine.arch,{SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}] := by
        unfold AssemblyPrinter.characterRequests;rw [if_pos cr];rfl
      rw [requests];exact bios
    have pair : (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) := by
      rw [ax,dx];simp only [AssemblyPrinter.putCharacter,if_pos cr];rfl
    exact ⟨final,events,run,core,observed,ip,sp,pair,regs,segments,common,loaded,stubFinal,words,quietFinal⟩
  · obtain ⟨final,events,run,core,bios,ip,sp,ax,dx,regs,segments,common,loaded,stubFinal,words,quietFinal⟩ :=
      fullCompile_put_char_single_execution_bios_events world profiles haltProfile waitProfile compiled pre data stub entry cr upper floor platform quiet
    simp only [if_neg cr]
    have observed : SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
      simpa only [AssemblyPrinter.characterRequests,if_neg cr,fullImagePrintContext,SectorLisp.X86.teletypeRequest,List.map_cons,List.map_nil] using bios
    have pair : (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) := by
      rw [ax,dx,fullImage_put_char_request_ax_word];simp only [AssemblyPrinter.putCharacter,if_neg cr]
    exact ⟨final,events,run,core,observed,ip,sp,pair,regs,segments,common,loaded,stubFinal,words,quietFinal⟩
end SlispCompiler.Correctness
