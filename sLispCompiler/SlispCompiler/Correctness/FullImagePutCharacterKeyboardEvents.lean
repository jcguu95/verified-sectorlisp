import SlispCompiler.Correctness.FullImagePutCharacterExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePutCharCrKeyboardEvents
import SlispCompiler.Correctness.FullImagePutCharSingleKeyboardEvents

/- Source putCharacter/characterRequests coincide with the genuine BIOS path.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_put_character_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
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
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)} keyboardCursor := by
  by_cases cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13
  · obtain ⟨final,events,run,core,bios,ip,sp,ax,dx,regs,segments,common,loaded,stubFinal,words,quietFinal,keyboardFinal⟩ :=
      fullCompile_put_char_cr_keyboard_events world auxiliary profiles haltProfile waitProfile compiled pre data stub keyboard entry cr upper floor platform quiet
    simp only [ite_eq_left cr]
    have observed : SectorLisp.X86.BiosExecution 13 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
      have requests : AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)=
          [SectorLisp.X86.teletypeRequest before.bus.machine.arch,{SectorLisp.X86.teletypeRequest before.bus.machine.arch with character:=10}] := by
        unfold AssemblyPrinter.characterRequests;rw [ite_eq_left cr];rfl
      rw [requests];exact bios
    have pair : (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) := by
      rw [ax,dx];simp only [AssemblyPrinter.putCharacter,ite_eq_left cr];rfl
    exact ⟨final,events,run,core,observed,ip,sp,pair,regs,segments,common,loaded,stubFinal,words,quietFinal,⟨keyboardFinal.queue,keyboardFinal.code,keyboardFinal.vector,keyboardFinal.stub⟩⟩
  · obtain ⟨final,events,run,core,bios,ip,sp,ax,dx,regs,segments,common,loaded,stubFinal,words,quietFinal,keyboardFinal⟩ :=
      fullCompile_put_char_single_keyboard_events world profiles haltProfile waitProfile compiled pre data stub keyboard entry cr upper floor platform quiet
    simp only [ite_eq_right cr]
    have observed : SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
      simpa only [AssemblyPrinter.characterRequests,ite_eq_right cr,fullImagePrintContext,SectorLisp.X86.teletypeRequest,List.map_cons,List.map_nil] using bios
    have pair : (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) := by
      rw [ax,dx,fullImage_put_char_request_ax_word];simp only [AssemblyPrinter.putCharacter,ite_eq_right cr]
    exact ⟨final,events,run,core,observed,ip,sp,pair,regs,segments,common,loaded,stubFinal,words,quietFinal,⟨keyboardFinal.queue,keyboardFinal.code,keyboardFinal.vector,keyboardFinal.stub⟩⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_put_character_keyboard_events
